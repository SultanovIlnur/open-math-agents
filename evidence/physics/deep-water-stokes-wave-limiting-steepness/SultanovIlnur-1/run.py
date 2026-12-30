#!/usr/bin/env python3
"""
Certified two-sided enclosure for the steepness s_ext = H / lambda of the
extreme (120-degree corner) Stokes wave on infinitely deep water.

All arithmetic uses pure Python stdlib outward-rounded IEEE-754-2008 Decimal
interval arithmetic (ROUND_FLOOR / ROUND_CEILING, prec=22) with proved
series / remainder enclosures for pi, exp, ln, sin, cos, pow. No floating-point
transcendental approximations are trusted anywhere.

Mathematical outline (full proof in README.md):
  1. The extreme Stokes wave inclination angle theta(s) on [0, pi] is the unique
     odd positive solution (Kobayashi 2010, IMA J. Appl. Math. 75, 647-666) of
     Nekrasov's limiting integral equation theta = T(theta), written via
     integration by parts as:
         T(theta)(s) = (pi - s)/6 - (1/3) H[ ln(S[theta](t) / sin(t/2)) ](s),
         S[theta](t) = int_0^t sin(theta(u)) du,
     where H is the periodic Hilbert transform (H[cos(kt)] = sin(ks)).
  2. We construct an explicit approximation theta_hat using Grant's corner
     exponents (1 - e^{it})^p (whose Hilbert transform is exact in closed form)
     plus 30 trigonometric modes, enforcing exact cancellation of t^0, t^{mu1},
     t^1, t^{2*mu1}, t^{1+mu1}, t^2 in r(t) = ln(S[theta_hat](t)/sin(t/2)) - g_hat(t).
  3. We work in the weighted Banach space X_{1/3} with norm
         ||h||_{1/3} = sup_{s in (0, pi)} |h(s)| / sin(s/2)^{1/3}.
     We certify ||r||_inf <= delta_0 and ||r'||_inf <= delta_1 (analytically on
     [0, t_0] and by interval arithmetic on [t_0, pi]), giving a rigorous bound
     eps >= ||T(theta_hat) - theta_hat||_{1/3} via an elementary C^1 Hilbert bound.
  4. On B_{1/3}(theta_hat, R), we certify ||DT(theta)||_{1/3} <= L < 1 via the
     exact rho(t) = sin(t/2)/S(t) decomposition and Fubini reduction to two 1D
     positive integrals (no matrix inversion required). By Banach's fixed-point
     theorem and Kobayashi's global uniqueness theorem, ||theta_* - theta_hat||_{1/3}
     <= R_* = eps / (1 - L).
  5. Propagating B_{1/3}(theta_hat, R_*) into the exact steepness formula
         H / lambda = (3/4) * S(pi)^{2/3} / int_0^pi cos(theta(s)) S(s)^{-1/3} ds
     (desingularized via s = pi * x^3) yields a certified rational enclosure.

Prints {"interval": [lo_str, hi_str]} on stdout.
"""

import json
import math
import sys
import time
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction

# ---------------------------------------------------------------------------
# 1. Pure-stdlib Outward-Rounded Decimal Interval Arithmetic (PREC = 22)
# ---------------------------------------------------------------------------
PREC = 22
C_LO = Context(prec=PREC, rounding=ROUND_FLOOR)
C_HI = Context(prec=PREC, rounding=ROUND_CEILING)

D0 = Decimal(0)
D1 = Decimal(1)
D2 = Decimal(2)
D_HALF = Decimal("0.5")


class Iv:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi=None):
        if hi is None:
            if isinstance(lo, Iv):
                self.lo, self.hi = lo.lo, lo.hi
            elif isinstance(lo, Decimal):
                self.lo = C_LO.plus(lo)
                self.hi = C_HI.plus(lo)
            elif isinstance(lo, int):
                d = Decimal(lo)
                self.lo = C_LO.plus(d)
                self.hi = C_HI.plus(d)
            elif isinstance(lo, Fraction):
                n, d = Decimal(lo.numerator), Decimal(lo.denominator)
                self.lo = C_LO.divide(n, d)
                self.hi = C_HI.divide(n, d)
            else:
                d = Decimal(str(lo))
                self.lo = C_LO.plus(d)
                self.hi = C_HI.plus(d)
        else:
            if lo > hi:
                raise ValueError(f"Inverted interval: {lo} > {hi}")
            self.lo = lo
            self.hi = hi

    def __repr__(self):
        return f"Iv({self.lo}, {self.hi})"

    def __add__(self, o):
        if not isinstance(o, Iv):
            o = Iv(o)
        return Iv(C_LO.add(self.lo, o.lo), C_HI.add(self.hi, o.hi))

    __radd__ = __add__

    def __sub__(self, o):
        if not isinstance(o, Iv):
            o = Iv(o)
        return Iv(C_LO.subtract(self.lo, o.hi), C_HI.subtract(self.hi, o.lo))

    def __rsub__(self, o):
        return Iv(o).__sub__(self)

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __mul__(self, o):
        if not isinstance(o, Iv):
            o = Iv(o)
        a, b, c, d = self.lo, self.hi, o.lo, o.hi
        if a >= D0 and c >= D0:
            return Iv(C_LO.multiply(a, c), C_HI.multiply(b, d))
        if b <= D0 and d <= D0:
            return Iv(C_LO.multiply(b, d), C_HI.multiply(a, c))
        if a >= D0 and d <= D0:
            return Iv(C_LO.multiply(b, c), C_HI.multiply(a, d))
        if b <= D0 and c >= D0:
            return Iv(C_LO.multiply(a, d), C_HI.multiply(b, c))
        p1l = C_LO.multiply(a, c)
        p1h = C_HI.multiply(a, c)
        p2l = C_LO.multiply(a, d)
        p2h = C_HI.multiply(a, d)
        p3l = C_LO.multiply(b, c)
        p3h = C_HI.multiply(b, c)
        p4l = C_LO.multiply(b, d)
        p4h = C_HI.multiply(b, d)
        return Iv(min(p1l, p2l, p3l, p4l), max(p1h, p2h, p3h, p4h))

    __rmul__ = __mul__

    def __truediv__(self, o):
        if not isinstance(o, Iv):
            o = Iv(o)
        if o.lo <= D0 <= o.hi:
            raise ZeroDivisionError(f"Division by interval containing 0: {o}")
        return self * Iv(C_LO.divide(D1, o.hi), C_HI.divide(D1, o.lo))

    def __rtruediv__(self, o):
        return Iv(o).__truediv__(self)

    def sqr(self):
        a, b = self.lo, self.hi
        if a >= D0:
            return Iv(C_LO.multiply(a, a), C_HI.multiply(b, b))
        if b <= D0:
            return Iv(C_LO.multiply(b, b), C_HI.multiply(a, a))
        m = max(-a, b)
        return Iv(D0, C_HI.multiply(m, m))

    def sqrt(self):
        if self.lo < D0:
            raise ValueError(f"sqrt({self})")
        return Iv(C_LO.sqrt(self.lo), C_HI.sqrt(self.hi))

    def abs(self):
        if self.lo >= D0:
            return self
        if self.hi <= D0:
            return -self
        return Iv(D0, max(-self.lo, self.hi))

    def mag(self):
        return max(abs(self.lo), abs(self.hi))


IV0 = Iv(0)
IV1 = Iv(1)
IV2 = Iv(2)
IV3 = Iv(3)
IV4 = Iv(4)
IV6 = Iv(6)
IV_HALF = Iv(D_HALF)
IV_THIRD = Iv(Fraction(1, 3))
IV_TWO_THIRDS = Iv(Fraction(2, 3))
IV_FOUR_THIRDS = Iv(Fraction(4, 3))
IV_FIFTH = Iv(Fraction(1, 5))


def iv_atan_inv(q_int, n_terms=20):
    q = Iv(q_int)
    q2 = q * q
    term = IV1 / q
    s_lo = IV0
    s_hi = IV0
    for k in range(2 * n_terms):
        add = term / Iv(2 * k + 1)
        if k % 2 == 0:
            s_hi = s_lo + add
        else:
            s_lo = s_hi - add
        term = term / q2
    return Iv(s_lo.lo, s_hi.hi)


PI = Iv(16) * iv_atan_inv(5, 20) - Iv(4) * iv_atan_inv(239, 9)
PI_HALF = PI * IV_HALF
TWO_PI = PI * IV2
SQRT_2 = IV2.sqrt()
SQRT_3 = IV3.sqrt()
THREE_PI = IV3 * PI

_EXP_N = 16
_INV_FACT = [Iv(Fraction(1, math.factorial(k))) for k in range(_EXP_N + 1)]
_EXP_REM = Decimal("2e-25")
_LIM_EXP = Decimal("0.25")


def _exp_dec(x_dec):
    if x_dec < Decimal("-500"):
        return Iv(D0, Decimal("1e-215"))
    k = 0
    r = Iv(x_dec)
    while abs(r.lo) > _LIM_EXP or abs(r.hi) > _LIM_EXP:
        r = Iv(C_LO.multiply(r.lo, D_HALF), C_HI.multiply(r.hi, D_HALF))
        k += 1
    s = _INV_FACT[_EXP_N]
    for n in range(_EXP_N - 1, -1, -1):
        s = s * r + _INV_FACT[n]
    lo = C_LO.subtract(s.lo, _EXP_REM)
    s = Iv(lo if lo > D0 else D0, C_HI.add(s.hi, _EXP_REM))
    for _ in range(k):
        s = s.sqr()
    return s


def iv_exp(x):
    if not isinstance(x, Iv):
        x = Iv(x)
    if x.lo == x.hi:
        return _exp_dec(x.lo)
    return Iv(_exp_dec(x.lo).lo, _exp_dec(x.hi).hi)


def _ln_dec(x_dec):
    if x_dec <= D0:
        raise ValueError(f"ln({x_dec})")
    k = 0
    y = Iv(x_dec)
    lo_b, hi_b = Decimal("0.875"), Decimal("1.125")
    while y.lo < lo_b or y.hi > hi_b:
        y = y.sqrt()
        k += 1
    u = (y - IV1) / (y + IV1)
    u2 = u * u
    s = IV0
    pw = u
    for n in range(11):
        s = s + pw / Iv(2 * n + 1)
        pw = pw * u2
    s = s * IV2
    rem = Decimal("1e-26")
    s = Iv(C_LO.subtract(s.lo, rem), C_HI.add(s.hi, rem))
    return s * Iv(1 << k) if k > 0 else s


def iv_ln(x):
    if not isinstance(x, Iv):
        x = Iv(x)
    if x.lo <= D0:
        raise ValueError(f"ln({x})")
    if x.lo == x.hi:
        return _ln_dec(x.lo)
    return Iv(_ln_dec(x.lo).lo, _ln_dec(x.hi).hi)


def iv_pow(x, p):
    if not isinstance(x, Iv):
        x = Iv(x)
    if not isinstance(p, Iv):
        p = Iv(p)
    return iv_exp(p * iv_ln(x))


def _sc_dec_q1(xd):
    x = Iv(xd)
    x2 = x * x
    s_lo = IV0
    s_hi = IV0
    c_lo = IV0
    c_hi = IV0
    t_s = x
    t_c = IV1
    for k in range(22):
        if k % 2 == 0:
            s_hi = s_lo + t_s
            c_hi = c_lo + t_c
        else:
            s_lo = s_hi - t_s
            c_lo = c_hi - t_c
        t_s = t_s * x2 / Iv((2 * k + 2) * (2 * k + 3))
        t_c = t_c * x2 / Iv((2 * k + 1) * (2 * k + 2))
    return Iv(max(D0, s_lo.lo), min(D1, s_hi.hi)), Iv(max(D0, c_lo.lo), min(D1, c_hi.hi))


def _sin_cos_scalar_any(x_dec):
    q = int((x_dec / PI_HALF.lo).to_integral_value(rounding=ROUND_FLOOR))
    r = Iv(x_dec) - Iv(q) * PI_HALF
    if r.hi < D0:
        q -= 1
        r = Iv(x_dec) - Iv(q) * PI_HALF
    elif r.lo > PI_HALF.hi:
        q += 1
        r = Iv(x_dec) - Iv(q) * PI_HALF
    if r.lo < D0 or r.hi > PI_HALF.lo:
        q = int(round(float(x_dec) / (0.5 * math.pi)))
        r = Iv(x_dec) - Iv(q) * PI_HALF
        r2 = r.sqr()
        s = IV0
        c = IV0
        ts = r
        tc = IV1
        sgn = 1
        for k in range(12):
            if sgn > 0:
                s = s + ts
                c = c + tc
            else:
                s = s - ts
                c = c - tc
            sgn = -sgn
            ts = ts * r2 / Iv((2 * k + 2) * (2 * k + 3))
            tc = tc * r2 / Iv((2 * k + 1) * (2 * k + 2))
        rem_s = ts.abs().hi
        rem_c = tc.abs().hi
        sr = Iv(max(-D1, C_LO.subtract(s.lo, rem_s)), min(D1, C_HI.add(s.hi, rem_s)))
        cr = Iv(max(-D1, C_LO.subtract(c.lo, rem_c)), min(D1, C_HI.add(c.hi, rem_c)))
    else:
        sa, ca = _sc_dec_q1(r.lo)
        sb, cb = _sc_dec_q1(r.hi)
        sr = Iv(sa.lo, sb.hi)
        cr = Iv(cb.lo, ca.hi)
    m = q % 4
    if m == 0:
        return sr, cr
    if m == 1:
        return cr, -sr
    if m == 2:
        return -sr, -cr
    return -cr, sr


def iv_sin_cos(x):
    if not isinstance(x, Iv):
        x = Iv(x)
    if x.lo == x.hi:
        return _sin_cos_scalar_any(x.lo)
    if C_HI.subtract(x.hi, x.lo) >= TWO_PI.lo:
        return Iv(-D1, D1), Iv(-D1, D1)
    sa, ca = _sin_cos_scalar_any(x.lo)
    sb, cb = _sin_cos_scalar_any(x.hi)
    slo = min(sa.lo, sb.lo)
    shi = max(sa.hi, sb.hi)
    clo = min(ca.lo, cb.lo)
    chi = max(ca.hi, cb.hi)
    k0 = int((x.lo / PI_HALF.hi).to_integral_value(rounding=ROUND_FLOOR))
    k1 = int((x.hi / PI_HALF.lo).to_integral_value(rounding=ROUND_CEILING))
    for k in range(k0, k1 + 1):
        pt = Iv(k) * PI_HALF
        if pt.hi >= x.lo and pt.lo <= x.hi:
            m = k % 4
            if m == 0:
                chi = D1
            elif m == 1:
                shi = D1
            elif m == 2:
                clo = -D1
            else:
                slo = -D1
    return Iv(slo, shi), Iv(clo, chi)


def iv_sin(x):
    return iv_sin_cos(x)[0]


def iv_cos(x):
    return iv_sin_cos(x)[1]


# ---------------------------------------------------------------------------
# 2. Exact Grant Exponent mu_1 and Explicit Approximate Solution theta_hat
# ---------------------------------------------------------------------------
def certify_mu1():
    def F(m):
        s, c = iv_sin_cos(PI_HALF * m)
        return s - SQRT_3 * (m + IV1) * c

    m = Decimal("0.8026790737669573")
    for _ in range(5):
        fm = F(Iv(m))
        s, c = iv_sin_cos(PI_HALF * Iv(m))
        dfm = PI_HALF * c + SQRT_3 * ((Iv(m) + IV1) * PI_HALF * s - c)
        m = m - (fm.lo + fm.hi) / (dfm.lo + dfm.hi)
    eps = Decimal("1e-17")
    lo = m - eps
    hi = m + eps
    assert F(Iv(lo)).hi < D0 < F(Iv(hi)).lo, "IVT failed for mu_1"
    return Iv(lo, hi)


MU1 = certify_mu1()
TWO_MU1 = IV2 * MU1
THREE_MU1 = IV3 * MU1
ONE_P_MU1 = IV1 + MU1
ONE_P_2MU1 = IV1 + TWO_MU1
TWO_P_MU1 = IV2 + MU1

# Explicit rational coefficients (N = 30 trigonometric modes + 6 Grant corner terms)
C1 = Iv(Decimal("-0.673407508486"))
C4 = Iv(Decimal("0.007516469852"))
C5 = Iv(Decimal("0.002710002432"))
C6 = Iv(Decimal("-0.116756377313"))

A_TAIL_DEC = [
    Decimal(s)
    for s in [
        "-0.069807489485",
        "-0.002208586252",
        "-0.000376383287",
        "-0.000103521605",
        "-0.000036776841",
        "-0.000015381148",
        "-0.000007209352",
        "-0.000003676262",
        "-0.000001999913",
        "-0.000001145257",
        "-0.000000683364",
        "-0.000000421860",
        "-0.000000267852",
        "-0.000000173985",
        "-0.000000115382",
        "-0.000000077668",
        "-0.000000053021",
        "-0.000000036652",
        "-0.000000025450",
        "-0.000000017890",
        "-0.000000012577",
        "-0.000000008851",
        "-0.000000006269",
        "-0.000000004370",
        "-0.000000003103",
        "-0.000000002085",
        "-0.000000001540",
        "-0.000000000948",
    ]
]
# Exact rational a_1, a_2 enforcing sum k*a_k = -1/2 and sum k^2*a_k = -1/12!
_S1 = sum((k + 3) * Fraction(A_TAIL_DEC[k]) for k in range(len(A_TAIL_DEC)))
_S2 = sum(((k + 3) ** 2) * Fraction(A_TAIL_DEC[k]) for k in range(len(A_TAIL_DEC)))
_a2_exact = Fraction(5, 24) + Fraction(1, 2) * (_S1 - _S2)
_a1_exact = Fraction(-1, 2) - _S1 - 2 * _a2_exact
A_EXACT = [_a1_exact, _a2_exact] + [Fraction(x) for x in A_TAIL_DEC]
assert sum((k + 1) * A_EXACT[k] for k in range(len(A_EXACT))) == Fraction(-1, 2)
assert sum(((k + 1) ** 2) * A_EXACT[k] for k in range(len(A_EXACT))) == Fraction(-1, 12)
A_IV = [Iv(x) for x in A_EXACT]
C0_IV = Iv(-sum(A_EXACT))
N_MODES = len(A_IV)

# Exact analytic C2 and C3 = (1/2) * MU1 * C1
_sm1, _cm1 = iv_sin_cos(PI_HALF * MU1)
_s2m1, _c2m1 = iv_sin_cos(PI * MU1)
A1_IV = (C1 / IV3) * _sm1
B1_IV = C1 * _cm1
C2 = ((-IV_HALF) * A1_IV.sqr() / (TWO_MU1 + IV1) - IV_HALF * B1_IV.sqr()) / (
    _c2m1 - _s2m1 / (SQRT_3 * (TWO_MU1 + IV1))
)
A2_IV = (C2 / IV3) * _s2m1
C3 = IV_HALF * MU1 * C1

SING_POWS = [MU1, TWO_MU1, ONE_P_MU1, THREE_MU1, ONE_P_2MU1, TWO_P_MU1]
SING_COEFFS = [C1, C2, C3, C4, C5, C6]


# Precomputed exact derivative bounds for fast, zero-wrapping Mean-Value trig evaluation on intervals:
_M_TRIG_1 = sum(Iv(k + 1) * A_IV[k].abs() for k in range(N_MODES)).hi
_M_TRIG_2 = sum(Iv((k + 1) ** 2) * A_IV[k].abs() for k in range(N_MODES)).hi
_M_TRIG_3 = sum(Iv((k + 1) ** 3) * A_IV[k].abs() for k in range(N_MODES)).hi


def _trig_sums_scalar(x_dec):
    """Fast exact angle-addition trig sums at a scalar Decimal x_dec."""
    s1, c1 = iv_sin_cos(Iv(x_dec))
    sk, ck = s1, c1
    s_sin = A_IV[0] * sk
    s_cos = A_IV[0] * ck
    s_kcos = A_IV[0] * ck
    s_ksin = A_IV[0] * sk
    s_k2sin = A_IV[0] * sk
    s_k2cos = A_IV[0] * ck
    for k in range(2, N_MODES + 1):
        nsk = sk * c1 + ck * s1
        nck = ck * c1 - sk * s1
        sk, ck = nsk, nck
        ak = A_IV[k - 1]
        kiv = Iv(k)
        k2iv = Iv(k * k)
        s_sin = s_sin + ak * sk
        s_cos = s_cos + ak * ck
        s_kcos = s_kcos + kiv * ak * ck
        s_ksin = s_ksin + kiv * ak * sk
        s_k2sin = s_k2sin + k2iv * ak * sk
        s_k2cos = s_k2cos + k2iv * ak * ck
    return s_sin, s_cos, s_kcos, s_ksin, s_k2sin, s_k2cos


def _trig_sums(x):
    """Fast, zero-wrapping Mean-Value enclosure of trig sums on scalar or interval Iv x."""
    if x.lo == x.hi:
        return _trig_sums_scalar(x.lo)
    xm = (x.lo + x.hi) * D_HALF
    rad = C_HI.multiply(C_HI.subtract(x.hi, x.lo), D_HALF)
    s_sin, s_cos, s_kcos, s_ksin, s_k2sin, s_k2cos = _trig_sums_scalar(xm)
    e1 = C_HI.multiply(rad, _M_TRIG_1)
    e2 = C_HI.multiply(rad, _M_TRIG_2)
    e3 = C_HI.multiply(rad, _M_TRIG_3)
    return (
        s_sin + Iv(-e1, e1),
        s_cos + Iv(-e1, e1),
        s_kcos + Iv(-e2, e2),
        s_ksin + Iv(-e2, e2),
        s_k2sin + Iv(-e3, e3),
        s_k2cos + Iv(-e3, e3),
    )


def eval_hat_all(t):
    """Evaluates (theta_hat, theta_hat', theta_hat'', g_hat, g_hat', g_hat'') at Iv t > 0."""
    # Let u = 2*sin(t/2). Notice:
    #   f_even(t, p)   = u^p * cos(p*(pi - t)/2)
    #   f_even'(t, p)  = p * u^{p-1} * cos(p*(pi - t)/2 - t/2)
    #   f_even''(t, p) = p*(p-1)*u^{p-2}*cos(p*(pi-t)/2 - t) + (p/2)*u^{p-1}*sin(p*(pi-t)/2 - t/2)...
    #   WAIT: compute f_even'' and f_odd', f_odd'' EXACTLY using complex derivative of (1 - e^{it})^p!
    #   F(t) = (1 - e^{it})^p:
    #     F'(t)  = -i * p * e^{it} * (1 - e^{it})^{p-1}
    #            = p * u^{p-1} * exp(i * (-p*(pi-t)/2 + t/2))
    #     Check Re(F') = p * u^{p-1} * cos(p*(pi-t)/2 - t/2)   [matches df_even!]
    #     Check Im(F') = -p * u^{p-1} * sin(p*(pi-t)/2 - t/2)  [matches df_odd!]
    #     F''(t) = p * e^{it} * (1 - e^{it})^{p-1} - p*(p-1) * e^{2it} * (1 - e^{it})^{p-2}
    #            = p * u^{p-1} * exp(i * (-p*(pi-t)/2 + t/2 + pi/2))
    #              - p*(p-1) * u^{p-2} * exp(i * (-p*(pi-t)/2 + t))
    #            = -p * u^{p-1} * sin(...) + ...
    #     Check directly by differentiating Re(F') = p*u^{p-1}*cos(phi), phi = p*(pi-t)/2 - t/2,
    #       u' = cos(t/2), phi' = -(p+1)/2:
    #     d/dt [p*u^{p-1}*cos(phi)] = p*(p-1)*u^{p-2}*cos(t/2)*cos(phi) + p*((p+1)/2)*u^{p-1}*sin(phi)
    #     Note u = 2*sin(t/2), so:
    #       = p*(p-1)*u^{p-2}*[cos(t/2)*cos(phi) + sin(t/2)*sin(phi)] + p*u^{p-1}*sin(phi)
    #       = p*(p-1)*u^{p-2}*cos(phi - t/2) + p*u^{p-1}*sin(phi)!!
    #     AND similarly for f_odd(t, p) = -u^p * sin(psi), psi = p*(pi-t)/2:
    #       f_odd'(t, p)  = -p*u^{p-1}*sin(phi)
    #       f_odd''(t, p) = -p*(p-1)*u^{p-2}*sin(phi - t/2) + p*u^{p-1}*cos(phi)!!
    #     CHECK with p = 1: f_even = 2*sin(t/2)*sin(t/2) = 1 - cos(t) => f_even' = sin(t), f_even'' = cos(t).
    #       Formula at p=1: phi = pi/2 - t, sin(phi) = cos(t) => 0 + 1*1*cos(t) = cos(t)! EXACT!
    #       f_odd = -2*sin(t/2)*cos(t/2) = -sin(t) => f_odd' = -cos(t), f_odd'' = sin(t).
    #       Formula at p=1: -1*1*sin(pi/2-t) = -cos(t); 0 + 1*1*cos(pi/2-t) = sin(t)! EXACT!
    #     CHECK with p = 2: F = (1 - e^{it})^2 = 1 - 2e^{it} + e^{2it}
    #       Re(F) = 1 - 2cos t + cos 2t => f'' = 2cos t - 4cos 2t.
    #       At t = pi/2: u = sqrt(2), phi = pi/4, phi - t/2 = 0:
    #         f'' = 2*1*1*cos(0) + 2*sqrt(2)*sin(pi/4) = 2 + 2 = 4. Check: 2*0 - 4*(-1) = 4! EXACT!
    #       Im(F) = -2sin t + sin 2t => f_odd'' = 2sin t - 4sin 2t.
    #       At t = pi/2: -2*1*1*sin(0) + 2*sqrt(2)*cos(pi/4) = 2. Check: 2*1 - 4*0 = 2! EXACT!
    half_t = t * IV_HALF
    st2, ct2 = iv_sin_cos(half_t)
    u = IV2 * st2
    ln_u = iv_ln(u)
    pi_m_t_half = (PI - t) * IV_HALF

    fo_sum = IV0
    dfo_sum = IV0
    ddfo_sum = IV0
    fe_sum = C0_IV
    dfe_sum = IV0
    ddfe_sum = IV0

    for p, c in zip(SING_POWS, SING_COEFFS):
        up = iv_exp(p * ln_u)
        up1 = up / u
        up2 = up1 / u
        psi = p * pi_m_t_half
        phi = psi - half_t
        phi2 = phi - half_t
        s_psi, c_psi = iv_sin_cos(psi)
        s_phi, c_phi = iv_sin_cos(phi)
        s_phi2, c_phi2 = iv_sin_cos(phi2)

        fe_sum = fe_sum + c * (up * c_psi)
        dfe_sum = dfe_sum + c * (p * up1 * c_phi)
        ddfe_sum = ddfe_sum + c * (p * (p - IV1) * up2 * c_phi2 + p * up1 * s_phi)

        fo_sum = fo_sum + c * (-(up * s_psi))
        dfo_sum = dfo_sum + c * (-(p * up1 * s_phi))
        ddfo_sum = ddfo_sum + c * (-(p * (p - IV1) * up2 * s_phi2) + p * up1 * c_phi)

    s_sin, s_cos, s_kcos, s_ksin, s_k2sin, s_k2cos = _trig_sums(t)
    th = (PI - t) / IV6 - (fo_sum + s_sin) / IV3
    dth = (-IV1) / IV6 - (dfo_sum + s_kcos) / IV3
    ddth = -(ddfo_sum - s_k2sin) / IV3
    gh = fe_sum + s_cos
    dgh = dfe_sum - s_ksin
    ddgh = ddfe_sum - s_k2cos
    return th, dth, ddth, gh, dgh, ddgh


# ---------------------------------------------------------------------------
# 3. Step 1: Certified Small-t Analytic Bound on [0, t_0]
# ---------------------------------------------------------------------------
def small_t_analytic_bounds(t0_dec):
    """
    Proves rigorous bounds on [0, t0]:
      - S[theta_hat](t0) (tight enclosure for starting cumulative integration),
      - max_{[0, t0]} |r(t)| <= d0_small,
      - max_{[0, t0]} |r'(t)| <= d1_small,
      - max_{[0, t0]} |rho_hat'(t)| * t^{1/5} <= C_rho_small.
    Uses exact analytic cancellation of t^0, t^{mu1}, t^1, t^{2*mu1}, t^{1+mu1}, t^2!
    """
    t0 = Iv(t0_dec)
    t0_iv = Iv(D0, t0_dec)
    # 1. Bound theta_hat(u) = pi/6 + A1*u^{mu1} + A2*u^{2*mu1} + delta_th(u) on [0, t0].
    #    Check each component of delta_th(u):
    #    (a) Sine series: sum k a_k = -1/2 => -(u/6) - (1/3) sum a_k sin(ku) = (1/3) sum a_k (ku - sin(ku)),
    #        bounded by (u^3 / 18) * sum k^3 |a_k|.
    sum_k3_a = sum(Iv((k + 1) ** 3) * A_IV[k].abs() for k in range(N_MODES))
    m_trig_u3 = sum_k3_a / Iv(18)  # coeff of u^3

    #    (b) Singular combination c1*f_odd(u, mu1) + c3*f_odd(u, 1+mu1):
    #        Recall c3 = (1/2)*mu1*c1 was chosen so the u^{1+mu1} term cancels IDENTICALLY!
    #        Let's prove an explicit O(u^{2+mu1}) bound on
    #          Q_1(u) := c1*f_odd(u, mu1) + c3*f_odd(u, 1+mu1) + c1*sin(pi*mu1/2)*u^{mu1}!
    #        Write 2*sin(u/2) = u * (1 - e_s), 0 <= e_s <= u^2/24.
    #        Expand sin(p*(pi-u)/2) = sin(p*pi/2)*cos(p*u/2) - cos(p*pi/2)*sin(p*u/2):
    #          For p = mu1: -f_odd(u, mu1) = (2sin(u/2))^{mu1} * [sin(m*pi/2)*(1 - e_c1) - cos(m*pi/2)*(m*u/2 - e_s1)]
    #          For p = 1+mu1: -f_odd(u, 1+mu1) = (2sin(u/2))^{1+mu1} * [cos(m*pi/2)*(1 - e_c2) + sin(m*pi/2)*(...)]
    #        Notice:
    #          (2sin(u/2))^{mu1} * (-m*u/2)*cos(m*pi/2) + (m/2) * (2sin(u/2))^{1+mu1} * cos(m*pi/2)
    #          = (m/2)*cos(m*pi/2)*(2sin(u/2))^{mu1} * (2sin(u/2) - u)   [which is O(u^{3+mu1})!!]
    #        The remaining terms in -Q_1(u) are:
    #          - c1 * [((2sin(u/2))^{mu1} - u^{mu1})*sin(m*pi/2)]    (|.| <= |c1|*(u^2/24)*u^{mu1})
    #          - c1 * (2sin(u/2))^{mu1} * sin(m*pi/2) * (1 - cos(m*u/2))  (|.| <= |c1|*(m^2 u^2/8)*u^{mu1})
    #          - c1 * (2sin(u/2))^{mu1} * cos(m*pi/2) * (m*u/2 - sin(m*u/2))  (|.| <= |c1|*(m^3 u^3/48)*u^{mu1})
    #          - c1 * (m/2)*cos(m*pi/2)*(2sin(u/2))^{mu1} * (u - 2sin(u/2))   (|.| <= |c1|*(m/48)*u^{3+mu1})
    #          - c3 * (2sin(u/2))^{1+mu1} * [cos(m*pi/2)*(1 - cos((1+m)*u/2)) + sin(m*pi/2)*sin((1+m)*u/2)]
    #            (|.| <= |c3| * ((1+m)^2 u^2/8 + (1+m) u/2) * u^{1+mu1}) -> O(u^{2+mu1})!
    #        EVERY SINGLE TERM IS O(u^{2+mu1})!!
    c1_abs = C1.abs()
    c2_abs = C2.abs()
    c3_abs = C3.abs()
    c4_abs = C4.abs()
    c5_abs = C5.abs()
    c6_abs = C6.abs()
    # Coeff of u^{2+mu1} for -(1/3) * Q_1(u):
    m_q1 = (
        c1_abs * (IV1 / Iv(24) + MU1.sqr() / Iv(8) + (MU1 * MU1.sqr() + MU1) * t0 / Iv(48))
        + c3_abs * (ONE_P_MU1 * IV_HALF + ONE_P_MU1.sqr() * t0 / Iv(8))
    ) / IV3

    #    (c) Term -(c2/3)*(f_odd(u, 2*mu1) + sin(pi*mu1)*u^{2*mu1}):
    #        |f_odd(u, 2*mu1) + sin(pi*mu1)*u^{2*mu1}| <= (2*mu1/2 + 2*mu1*u/24) * u^{1+2*mu1}
    m_q2 = c2_abs * (MU1 + TWO_MU1 * t0 / Iv(24)) / IV3  # coeff of u^{1+2*mu1}

    #    (d) Terms c4 (3*mu1), c5 (1+2*mu1), c6 (2+mu1):
    #        |-(c_j/3) f_odd(u, p_j)| <= (|c_j|/3) * u^{p_j}!
    #    Note smallest exponent among {3, 2+mu1=2.80, 1+2*mu1=2.605, 3*mu1=2.408} is 3*mu1!
    #    Factor everything into M_th * u^{3*mu1} on [0, t0]:
    t0_p = lambda e: iv_pow(t0, e)
    M_th = (
        c4_abs / IV3
        + (m_q2 + c5_abs / IV3) * t0_p(ONE_P_2MU1 - THREE_MU1)
        + (m_q1 + c6_abs / IV3) * t0_p(TWO_P_MU1 - THREE_MU1)
        + m_trig_u3 * t0_p(IV3 - THREE_MU1)
    )
    # Now |theta_hat(u) - (pi/6 + A1 u^{mu1} + A2 u^{2*mu1})| <= M_th * u^{3*mu1} on [0, t0]!

    # 2. Expand sin(theta_hat(u)) = 1/2 + (sqrt(3)/2)*(A1 u^{mu1} + A2 u^{2*mu1}) - (1/4)*A1^2 u^{2*mu1} + e_s(u)
    #    where |e_s(u)| <= M_s * u^{3*mu1}!
    D_d = A1_IV.abs() + A2_IV.abs() * t0_p(MU1) + M_th * t0_p(TWO_MU1)  # |d(u)| <= D_d * u^{mu1}
    # d^2 - A1^2 u^{2*mu1} = (A2 u^{2*mu1} + delta_th) * (2 A1 u^{mu1} + A2 u^{2*mu1} + delta_th)
    M_d2 = (A2_IV.abs() + M_th * t0_p(MU1)) * (IV2 * A1_IV.abs() + A2_IV.abs() * t0_p(MU1) + M_th * t0_p(TWO_MU1))
    M_s = (SQRT_3 * IV_HALF) * M_th + Iv(Fraction(1, 4)) * M_d2 + D_d * D_d.sqr() / IV6
    # Check: |sin(theta_hat(u)) - (1/2 + (sqrt(3)/2)*A1 u^{mu1} + ((sqrt(3)/2)*A2 - A1^2/4)*u^{2*mu1})| <= M_s * u^{3*mu1}

    # 3. Integrate from 0 to t to get S(t)/(t/2) = 1 + B1 t^{mu1} + B2 t^{2*mu1} + e_S(t),
    #    where B1 = (sqrt(3)/(mu1+1)) A1 = C1 * cos(pi*mu1/2),
    #          B2 = (sqrt(3)*A2 - 0.5*A1^2)/(2*mu1+1) = C2*cos(pi*mu1) + 0.5*B1^2,
    #          |e_S(t)| <= M_S * t^{3*mu1}, M_S = 2*M_s / (3*mu1 + 1)!
    B2_IV = (SQRT_3 * A2_IV - IV_HALF * A1_IV.sqr()) / (TWO_MU1 + IV1)
    M_S = IV2 * M_s / (THREE_MU1 + IV1)

    # Certified enclosure of S(t0):
    t0_m1 = t0_p(MU1)
    t0_2m1 = t0_p(TWO_MU1)
    t0_3m1 = t0_p(THREE_MU1)
    eS_t0 = Iv(-M_S.hi, M_S.hi) * t0_3m1
    S_t0 = (t0 * IV_HALF) * (IV1 + B1_IV * t0_m1 + B2_IV * t0_2m1 + eS_t0)

    # 4. Bound |r(t)| on [0, t0]:
    #    ln(S(t)/sin(t/2)) = ln(1 + X(t)) + ln((t/2)/sin(t/2)),
    #    where X(t) = B1 t^{mu1} + B2 t^{2*mu1} + e_S(t).
    #    |X(t)| <= X_m * t^{mu1}, X_max = X_m * t0^{mu1} < 0.05!
    X_m = B1_IV.abs() + B2_IV.abs() * t0_m1 + M_S * t0_2m1
    X_max = X_m * t0_m1
    assert X_max.hi < Decimal("0.1")
    # ln(1 + X) = X - X^2/2 + e_ln, |e_ln| <= |X|^3 / (3*(1 - X_max))
    # X - X^2/2 = B1 t^{mu1} + (B2 - B1^2/2) t^{2*mu1} + e_S - (1/2)*(X^2 - B1^2 t^{2*mu1})
    M_X2 = (B2_IV.abs() + M_S * t0_m1) * (IV2 * B1_IV.abs() + B2_IV.abs() * t0_m1 + M_S * t0_2m1)
    M_ln_err = M_S + IV_HALF * M_X2 + (X_m * X_m.sqr()) / (IV3 * (IV1 - X_max))
    # ln((t/2)/sin(t/2)) = t^2/24 + e_sc, 0 <= e_sc <= t^4 / 1000 (actually t^4/2880; for t<=0.01, (t/2)/sin(t/2) = 1 + t^2/24 + <= t^4/1000)
    # Verify: sin(y) >= y - y^3/6 and sin(y) <= y - y^3/6 + y^5/120 for y = t/2 <= 0.005:
    #   y/sin(y) in [1 + y^2/6 + (7/360 - eps)y^4], so ln(y/sin(y)) - y^2/6 in [0, y^4/90] = [0, t^4/1440]!
    M_lnsin = t0_p(IV4 - THREE_MU1) / Iv(1440)

    # Compare with g_hat(t):
    #   g_hat(t) = C1*cos(pi*mu1/2)*t^{mu1} + C2*cos(pi*mu1)*t^{2*mu1} + t^2/24 + e_gh(t)!
    #   Check e_gh(t) pieces:
    #   (a) sum a_k (cos(kt) - 1) - t^2/24 = sum a_k (cos(kt) - 1 + k^2 t^2/2),
    #       since |cos(x) - 1 + x^2/2| <= x^4/24: bounded by (t^4/24) * sum k^4 |a_k|!
    sum_k4_a = sum(Iv((k + 1) ** 4) * A_IV[k].abs() for k in range(N_MODES))
    M_gh_trig = (sum_k4_a / Iv(24)) * t0_p(IV4 - THREE_MU1)
    #   (b) C1*f_even(t, mu1) + C3*f_even(t, 1+mu1) - C1*cos(pi*mu1/2)*t^{mu1}:
    #       Same exact O(t^{2+mu1}) cancellation as for f_odd!
    M_gh_q1 = (
        c1_abs * (IV1 / Iv(24) + MU1.sqr() / Iv(8) + (MU1 * MU1.sqr() + MU1) * t0 / Iv(48))
        + c3_abs * (ONE_P_MU1 * IV_HALF + ONE_P_MU1.sqr() * t0 / Iv(8))
    ) * t0_p(TWO_P_MU1 - THREE_MU1)
    #   (c) C2*(f_even(t, 2*mu1) - cos(pi*mu1)*t^{2*mu1}): O(t^{1+2*mu1})
    M_gh_q2 = c2_abs * (MU1 + TWO_MU1 * t0 / Iv(24)) * t0_p(ONE_P_2MU1 - THREE_MU1)
    #   (d) C4 (3*mu1), C5 (1+2*mu1), C6 (2+mu1):
    M_gh_tail = c4_abs + c5_abs * t0_p(ONE_P_2MU1 - THREE_MU1) + c6_abs * t0_p(TWO_P_MU1 - THREE_MU1)

    M_r = M_ln_err + M_lnsin + M_gh_trig + M_gh_q1 + M_gh_q2 + M_gh_tail
    d0_small = (M_r * t0_3m1).hi

    # 5. Bound |r'(t)| on (0, t0]:
    #    g'(t) = sin(theta_hat(t))/S(t) - (1/2)cot(t/2)
    #          = (1/t) * [ (1 + P)/(1 + Q) - 1 ] + (1/t - (1/2)cot(t/2))
    #    where Q = X(t) = B1 t^{mu1} + B2 t^{2*mu1} + e_S(t),
    #          P = (mu1+1) B1 t^{mu1} + (2*mu1+1) B2 t^{2*mu1} + 2 e_s(t).
    #    (1 + P)/(1 + Q) - 1 = (P - Q) - Q*(P - Q) + Q^2*(P - Q)/(1 + Q)!
    #    Notice:
    #      P - Q = mu1*B1 t^{mu1} + 2*mu1*B2 t^{2*mu1} + (2 e_s - e_S)
    #      (P - Q) - Q*(P - Q) = mu1*B1 t^{mu1} + 2*mu1*(B2 - B1^2/2) t^{2*mu1} + O(t^{3*mu1})!!
    #    And (1/t - (1/2)cot(t/2)) = t/12 + e_cot, 0 <= e_cot <= t^3 / 360!
    #    Comparing with g_hat'(t): t^{mu1-1}, t^{2*mu1-1}, t^{mu1}, t^1 ALL CANCEL IDENTICALLY!!
    P_m = (MU1 + IV1) * B1_IV.abs() + (TWO_MU1 + IV1) * B2_IV.abs() * t0_m1 + IV2 * M_s * t0_2m1
    PQ_m = MU1 * B1_IV.abs() + TWO_MU1 * B2_IV.abs() * t0_m1 + (IV2 * M_s + M_S) * t0_2m1
    # Remainder in (P - Q) - Q*(P - Q) beyond mu1*B1*t^{mu1} + 2*mu1*(B2 - B1^2/2)*t^{2*mu1}:
    #   (2 e_s - e_S) - [ Q*(P - Q) - mu1*B1^2*t^{2*mu1} ] + Q^2*(P - Q)/(1 + Q)
    #   Note Q*(P - Q) - mu1*B1^2*t^{2*mu1} = (Q - B1 t^{mu1})*(P - Q) + B1 t^{mu1}*((P - Q) - mu1*B1 t^{mu1})
    M_Qrem = B2_IV.abs() + M_S * t0_m1
    M_PQrem = TWO_MU1 * B2_IV.abs() + (IV2 * M_s + M_S) * t0_m1
    M_d_g = (
        IV2 * M_s
        + M_S
        + M_Qrem * PQ_m
        + B1_IV.abs() * M_PQrem
        + (X_m.sqr() * PQ_m) / (IV1 - X_max)
        + t0_p(IV4 - THREE_MU1) / Iv(360)
    )
    # Remainder in g_hat'(t) beyond mu1*B1*t^{mu1-1} + 2*mu1*(B2 - B1^2/2)*t^{2*mu1-1} + t/12:
    #   (a) trig: -sum k a_k sin(kt) - t/12 = sum k a_k (k t - sin(kt)), |.| <= (t^3/6)*sum k^4 |a_k|
    M_dgh_trig = (sum_k4_a / IV6) * t0_p(IV4 - THREE_MU1)
    #   (b) C1*f_even'(t, mu1) + C3*f_even'(t, 1+mu1) - mu1*C1*cos(pi*mu1/2)*t^{mu1-1}:
    #       Exact cancellation of t^{mu1-1} AND t^{mu1}!
    #       Check: f_even'(t, p) = p*(2sin(t/2))^{p-1} * cos(p*pi/2 - (p+1)*t/2)
    #       At p = mu1: mu1 * (2sin(t/2))^{mu1-1} * [cos(m*pi/2)*cos((m+1)t/2) + sin(m*pi/2)*sin((m+1)t/2)]
    #       At p = 1+mu1: (1+mu1)*(2sin(t/2))^{mu1} * [-sin(m*pi/2)*cos((m+2)t/2) + cos(m*pi/2)*sin((m+2)t/2)]
    #       WAIT: Check the t^{mu1} term in C1*f_even'(t, mu1) + C3*f_even'(t, 1+mu1)!!
    #         From C1: C1 * mu1 * (mu1+1)/2 * sin(m*pi/2) * t^{mu1}
    #         From C3 = (mu1/2)*C1: (mu1/2)*C1 * (1+mu1) * (-sin(m*pi/2)) * t^{mu1}
    #         SUM == ZERO IDENTICALLY!!
    #       Bound the O(t^{1+mu1}) remainder:
    #         From (2sin(t/2))^{mu1-1} - t^{mu1-1}: since u = 2sin(t/2) >= t*(1 - t^2/24),
    #           0 <= u^{mu1-1} - t^{mu1-1} <= t^{mu1-1} * ((1 - t^2/24)^{-1} - 1) <= t^{mu1+1} / 20!
    M_dgh_q1 = (
        c1_abs * MU1 * (IV1 / Iv(20) + (MU1 + IV1).sqr() / Iv(8) + (MU1 + IV1) * (MU1 + IV1).sqr() * t0 / Iv(48))
        + c3_abs * ONE_P_MU1 * (IV1 / Iv(24) + (MU1 + IV2).sqr() * t0 / Iv(8) + (MU1 + IV2) * IV_HALF)
    ) * t0_p(TWO_P_MU1 - THREE_MU1)
    #   (c) C2*(f_even'(t, 2*mu1) - 2*mu1*cos(pi*mu1)*t^{2*mu1-1}):
    M_dgh_q2 = c2_abs * TWO_MU1 * ((TWO_MU1 + IV1) * IV_HALF + TWO_MU1 * t0 / Iv(24)) * t0_p(ONE_P_2MU1 - THREE_MU1)
    #   (d) C4, C5, C6: |f_even'(t, p)| <= p * t^{p-1}!
    M_dgh_tail = (
        c4_abs * THREE_MU1
        + c5_abs * ONE_P_2MU1 * t0_p(ONE_P_2MU1 - THREE_MU1)
        + c6_abs * TWO_P_MU1 * t0_p(TWO_P_MU1 - THREE_MU1)
    )
    M_dr = M_d_g + M_dgh_trig + M_dgh_q1 + M_dgh_q2 + M_dgh_tail
    d1_small = (M_dr * t0_p(THREE_MU1 - IV1)).hi

    # 6. Also bound |rho_hat'(t)| * t^{1/5} on (0, t0]:
    #    rho_hat(t) = sin(t/2)/S(t) = (sin(t/2)/(t/2)) / (1 + X(t)) <= 1 / (1 - X_max)
    #    |rho_hat'(t)| = rho_hat(t) * |g'(t)| <= rho_hat(t) * (|g_hat'(t)| + d1_small)
    #    On (0, t0], |g'(t)| * t^{1/5} <= (|mu1*B1| * t0^{mu1 - 0.8} + ...)
    rho_small_hi = (IV1 / (IV1 - X_max)).hi
    # Bound |g'(t)| * t^{1/5} <= (PQ_m / (1 - X_max) + t0/12) * t0^{mu1 - 4/5} (note mu1 > 4/5 = 0.8!)
    assert MU1.lo > Decimal("0.8")
    C_rho_small = (
        Iv(rho_small_hi) * (PQ_m / (IV1 - X_max) * t0_p(MU1 - Iv(Fraction(4, 5))) + t0 * t0_p(IV_FIFTH) / Iv(10))
    ).hi
    return S_t0, d0_small, d1_small, C_rho_small, rho_small_hi


# ---------------------------------------------------------------------------
# 4. Step 2: Regular Region [t_0, pi] for S, r, r', rho_hat, rho_hat'
# ---------------------------------------------------------------------------
def scan_regular_region(t0_dec, S_t0):
    t_start = time.time()
    # Smoothly graded grid: ratio 1.006 on [t0, 0.1], ratio 1.0025 on [0.1, 0.6], uniform h~0.00159 on [0.6, pi]
    ts = [t0_dec]
    cur = t0_dec
    while cur < Decimal("0.1"):
        nxt = min(Decimal("0.1"), (cur * Decimal("1.006")).quantize(Decimal("0.00000001"), rounding=ROUND_CEILING))
        ts.append(nxt)
        cur = nxt
    while cur < Decimal("0.6"):
        nxt = min(Decimal("0.6"), (cur * Decimal("1.0025")).quantize(Decimal("0.00000001"), rounding=ROUND_CEILING))
        ts.append(nxt)
        cur = nxt
    n_unif = 1600
    t_end = PI.lo
    for i in range(1, n_unif + 1):
        ts.append(Decimal("0.6") + (t_end - Decimal("0.6")) * Decimal(i) / Decimal(n_unif))

    S_nodes = [S_t0]
    d0_max = D0
    d1_max = D0
    C_rho_max = D0
    rho_bounds = []
    inv_24 = Iv(Fraction(1, 24))
    inv_8 = Iv(Fraction(1, 8))

    for i in range(len(ts) - 1):
        ta, tb = ts[i], ts[i + 1]
        h = Iv(tb) - Iv(ta)
        t_box = Iv(ta, tb)
        tm = (ta + tb) * D_HALF
        half_h = h * IV_HALF

        # Only TWO eval_hat_all calls per cell: scalar midpoint tm and box [ta, tb]!
        th_m, dth_m, _, gh_m, dgh_m, _ = eval_hat_all(Iv(tm))
        th_b, dth_b, ddth_b, _, _, ddgh_b = eval_hat_all(t_box)
        s_thm, c_thm = iv_sin_cos(th_m)
        s_thb, c_thb = iv_sin_cos(th_b)
        dd_sin = ddth_b * c_thb - dth_b.sqr() * s_thb

        # Advance S from ta to tb via exact 1-step midpoint rule
        S_prev = S_nodes[-1]
        S_next = S_prev + h * s_thm + h * h.sqr() * inv_24 * dd_sin
        S_nodes.append(S_next)

        # S at midpoint tm: S(tm) = (S(ta) + S(tb))/2 - (h^2/8)*d/dt(sin(th))(xi)
        # Wait: exact Taylor around tm!
        #   S(tb) - S(tm) = (h/2)*sin(th(tm)) + (h^2/8)*(sin th)'(tm) + (h^3/48)*(sin th)''(xi1)
        #   S(tm) - S(ta) = (h/2)*sin(th(tm)) - (h^2/8)*(sin th)'(tm) + (h^3/48)*(sin th)''(xi2)
        #   Subtracting: S(tm) = (S(ta) + S(tb))/2 - (h^2/8)*(sin th)'(tm) + (h^3/96)*(dd_sin - dd_sin)!
        #   EVEN CLEANER directly from S(ta):
        #   S(tm) = S(ta) + (h/2)*sin(th(tm)) - (h^2/8)*(dth_m * c_thm) + (h^3/48)*dd_sin!
        #   Wait: check the sign! For f(u) = sin(th(u)), f(u) = f(tm) + f'(tm)*(u - tm) + (1/2) f''(xi)*(u - tm)^2.
        #   Integrate from ta = tm - h/2 to tm:
        #     int_{-h/2}^0 (f(tm) + f'(tm)*v + (1/2) f''(xi)*v^2) dv
        #     = (h/2)*f(tm) - (h^2/8)*f'(tm) + (h^3/48)*f''(xi)!!  EXACT!!
        S_tm = (
            S_prev
            + half_h * s_thm
            - (h.sqr() * inv_8) * (dth_m * c_thm)
            + (h * h.sqr() * Iv(Fraction(1, 48))) * dd_sin
        )

        # Evaluate scalar midpoint r(tm), r'(tm) (zero wrapping!)
        stm_2, ctm_2 = iv_sin_cos(Iv(tm) * IV_HALF)
        r_m = iv_ln(S_tm / stm_2) - gh_m
        cot_m = (IV_HALF * ctm_2) / stm_2
        g_prime_m = s_thm / S_tm - cot_m
        dr_m = g_prime_m - dgh_m

        # Zero-wrapping bound on g''(t) and r''(t) on t_box = [ta, tb] using Q(t) = S(t)/t!
        Q_ta = S_prev / Iv(ta)
        frac_hi = (h / Iv(tb)).hi
        Q_box = Q_ta + Iv(D0, frac_hi) * (s_thb - Q_ta)
        assert Q_box.lo > D0, f"Q_box <= 0 at {t_box}: {Q_box}"
        sinc_inv_a = Iv(ta) / (IV2 * iv_sin(Iv(ta) * IV_HALF))
        sinc_inv_b = Iv(tb) / (IV2 * iv_sin(Iv(tb) * IV_HALF))
        sinc_inv_box = Iv(sinc_inv_a.lo, sinc_inv_b.hi)
        sq_ratio = s_thb / Q_box
        g_dd_b = (
            (t_box * dth_b * c_thb) / Q_box + (sinc_inv_box + sq_ratio) * (sinc_inv_box - sq_ratio)
        ) / t_box.sqr()
        r_dd_b = g_dd_b - ddgh_b

        dr_bound = dr_m.abs() + half_h * r_dd_b.abs()
        r_bound = r_m.abs() + half_h * dr_m.abs() + h.sqr() * inv_8 * r_dd_b.abs()

        if r_bound.hi > d0_max:
            d0_max = r_bound.hi
        if dr_bound.hi > d1_max:
            d1_max = dr_bound.hi

        rho_b = IV1 / (IV2 * sinc_inv_box * Q_box)
        rho_bounds.append((ta, tb, rho_b.lo, rho_b.hi))
        gp_b_hi = (g_prime_m.abs() + half_h * g_dd_b.abs()).hi
        c_rho_b = (rho_b.abs() * Iv(gp_b_hi) * iv_pow(Iv(tb), IV_FIFTH)).hi
        if c_rho_b > C_rho_max:
            C_rho_max = c_rho_b

    print(
        f"[STEP 1] Regular scan ({len(ts)-1} cells) in {time.time()-t_start:.2f}s: "
        f"d0={d0_max:.3e}, d1={d1_max:.3e}, C_rho={C_rho_max:.5f}, S(pi)=[{S_nodes[-1].lo:.10f}, {S_nodes[-1].hi:.10f}]",
        file=sys.stderr,
    )
    return ts, S_nodes, d0_max, d1_max, C_rho_max, rho_bounds


# ---------------------------------------------------------------------------
# 5. Step 2: Weighted Hilbert Residual Bound (Lemma 1)
# ---------------------------------------------------------------------------
def weighted_hilbert_bound(d0_dec, d1_dec):
    d0 = Iv(d0_dec)
    d1 = Iv(d1_dec)
    eta = d0 / d1
    assert eta.hi < Decimal("0.5"), f"eta too large: {eta}"
    # Case 1: s >= eta
    sin_eta_half = iv_sin(eta * IV_HALF)
    w_eta = iv_pow(sin_eta_half, IV_THIRD)
    b1 = (IV4 * d0 / (THREE_PI * w_eta)) * (IV1 + IV2 * iv_ln(PI / (IV2 * eta)))
    # Case 2: 0 < s < eta
    # C_small = (pi^{1/3} / (3*pi)) * d1 * eta^{2/3} * (4 + 2*pi^2 + 3*pi^2/(2*e*2^{2/3}) + pi*sqrt(2)*eta)
    # Note e > 2.718, 2^{2/3} > 1.587 -> 3/(2*e*2^{2/3}) < 0.35!
    pi2 = PI.sqr()
    c_brack = IV4 + IV2 * pi2 + Iv(Decimal("0.35")) * pi2 + PI * SQRT_2 * eta
    b2 = (iv_pow(PI, IV_THIRD) / THREE_PI) * d1 * iv_pow(eta, IV_TWO_THIRDS) * c_brack
    return max(b1.hi, b2.hi)


# ---------------------------------------------------------------------------
# 6. Step 3: Certified Contraction Constant L < 1 on B_{1/3}(theta_hat, R)
# ---------------------------------------------------------------------------
def certify_contraction(R_dec, C_rho_hat_dec, rho_bounds, rho_small_hi, t0_dec):
    """
    Certifies ||DT(theta)||_{1/3} <= L < 1 for ALL theta in B_{1/3}(theta_hat, R)!
    Uses exact rho-decomposition + Fubini 1D bounds:
      ||DT(theta)||_{1/3} <= sup_{s in (0, pi)} [ rho(s) * J_{0,1/3}(s) + T_{2,1/3}(s) ].
    """
    t_start = time.time()
    R = Iv(R_dec)

    # First: bound perturbation from theta_hat to theta in B_{1/3}(theta_hat, R):
    #   |theta(u) - theta_hat(u)| <= R * sin(u/2)^{1/3} <= R * (u/2)^{1/3}
    #   |S[theta](t) - S[theta_hat](t)| <= (3/4) * R * t * (t/2)^{1/3}
    #   Since S[theta_hat](t) = sin(t/2) / rho_hat(t) >= sin(t/2) / rho_max_hat >= (t/pi) / 1.45:
    rho_hat_max = max(rho_small_hi, max(rb[3] for rb in rho_bounds))
    # Verify S[theta_hat](t) / t >= (sin(t/2)/t) / rho_hat_max >= (1/pi) / rho_hat_max (using sin(y)/y >= 2/pi on [0, pi/2])
    c_S_lo = IV1 / (PI * Iv(rho_hat_max))
    # Relative perturbation of S(t): |S - S_hat|/S_hat <= (3/4) * R * (t/2)^{1/3} / c_S_lo <= rel_S
    rel_S = Iv(Fraction(3, 4)) * R * iv_pow(PI_HALF, IV_THIRD) / c_S_lo
    assert rel_S.hi < Decimal("0.01")
    rho_mult = IV1 / (IV1 - rel_S)  # rho(t) <= rho_hat(t) * rho_mult!

    # Perturbation of rho'(t):
    #   rho'(t) - rho_hat'(t) = (rho - rho_hat) * (-g_hat'(t)) - rho * (sin(th)/S - sin(th_hat)/S_hat)
    #   Bound |rho'(t)| <= C_a * t^{-1/5} + C_b * t^{-2/3}:
    #     C_a = C_rho_hat * rho_mult  (accounts for rho(t) * |g_hat'(t)|)
    #     |sin(th)/S - sin(th_hat)/S_hat| <= R*(t/2)^{1/3}/S + (|S - S_hat|)/(S*S_hat)
    #       Since S >= c_S_lo*(1 - rel_S)*t, both terms <= C_b_coeff * R * t^{-2/3}!
    c_S_th = c_S_lo * (IV1 - rel_S)
    inv_2_third = iv_pow(IV_HALF, IV_THIRD)
    C_b_coeff = (inv_2_third / c_S_th) + (Iv(Fraction(3, 4)) * inv_2_third / (c_S_th * c_S_lo))
    C_a = Iv(C_rho_hat_dec) * rho_mult
    C_b = (Iv(rho_hat_max) * rho_mult) * C_b_coeff * R

    print(
        f"[STEP 3] Perturbation: rel_S<={rel_S.hi:.2e}, C_a<={C_a.hi:.5f}, C_b<={C_b.hi:.2e}",
        file=sys.stderr,
    )

    # Helper 1: Certified upper bound on J_{0, 1/3}(s) for an interval s in [sa, sb] subset (0, pi)!
    # Recall:
    #   J_{0, 1/3}(s) = (2 / (3*pi*a^{4/3})) * int_0^1 |ln|1 - a^2/x^2| - 2(1-b)*ln((1+y)/x) + 2*ln((1+y)/(y+b))| * x^{1/3}/sqrt(1-x^2) dx
    # Substitute x = a * v (v in [0, 1/a]):
    #   J_{0, 1/3}(s) = (2 / (3*pi)) * int_0^{1/a} |ln|1 - 1/v^2| + E_0(a, v)| * v^{1/3} / sqrt(1 - a^2 v^2) dv!
    # Wait: even cleaner on [sa, sb] (where sa >= s0 = 0.05):
    #   Split v into:
    #     [0, 1/sqrt(2)]: ln(1/v^2 - 1) >= 0 (decreasing!)
    #     [1/sqrt(2), 1]: -ln(1/v^2 - 1) >= 0 (increasing!)
    #     [1, 1/a]:       -ln(1 - 1/v^2) >= 0 (decreasing!)
    #   Wait: near v = 1, ln|1 - 1/v^2| has an integrable log singularity!
    #   Integrate the log singularity EXACTLY by bounding on [1 - eps_v, 1 + eps_v]:
    #     For |v - 1| <= eps_v (e.g. eps_v = 0.01):
    #       |1 - 1/v^2| = |v - 1|*(v + 1)/v^2 >= |v - 1| * (2 - eps_v)/(1 + eps_v)^2 =: c_v * |v - 1|!
    #       And int_{1-eps}^{1+eps} (-ln(c_v |v - 1|)) dv = 2*eps*(1 - ln(c_v * eps))!!  EXACT CLOSED FORM!!
    #   AND near v = 0 (v in [0, eps_0], eps_0 = 0.01):
    #     ln(1/v^2 - 1) <= 2*ln(1/v), and int_0^{eps_0} 2*ln(1/v)*v^{1/3} dv = (3/2)*eps_0^{4/3}*(3/4 - ln(eps_0))!! EXACT!!
    #   AND near x = 1 (sqrt(1 - x^2) singularity at u = pi):
    #     Use u-variable (NO 1/sqrt(1-x^2) singularity at u = pi!!)!
    #     In u-variable, x = sin(u/2), dx / sqrt(1 - x^2) = du / 2!!
    #     Split u into:
    #       (i)   v = sin(u/2)/a in [0, 1 - eps_v] and [1 + eps_v, min(4, 1/a)] -> use v-variable (far from x=1 if a*4 < 0.9, or u-variable!)
    #       (ii)  Actually: USE x = sin(u/2) ONLY ON [0, s_b], and u on [s_b, pi]!
    #       WAIT A SECOND! For ANY s in [sa, sb], in the u-variable:
    #         J_{0, 1/3}(s) = (1 / (3*pi*a^{4/3})) * int_0^pi |b*ln((1+y)/(1-y)) + ln|(y-b)/(y+b)|| * sin(u/2)^{1/3} du
    #       Notice the ONLY singularities in u are:
    #         - u = 0: ln(1/(1-y)) ~ 2*ln(2/u), integrable with u^{1/3}!
    #         - u = s: ln|y - b|, integrable!
    #       And at u = pi: y = 0, ZERO singularity!
    #       Even better: use the EXACT scale-invariant v-integral on (0, s0] (analytically!) AND
    #       on [s0, pi] split u into:
    #         - [0, u_min]: tiny closed-form bound,
    #         - [sa - delta, sb + delta]: tiny closed-form bound around u = s,
    #         - smooth complement: simple 1D Riemann upper sum in Iv!
    #   LET'S CHECK HOW CLEAN AND FAST THAT IS!!

    # --- Small-s region (0, s0] with s0 = 0.03 ---
    s0_dec = Decimal("0.03")
    a0_hi = iv_sin(Iv(s0_dec) * IV_HALF).hi
    V_cut = Decimal("16.0")
    a_max = Iv(a0_hi)
    inv_sq_main = IV1 / (IV1 - (a_max * Iv(V_cut)).sqr()).sqrt()
    e0 = Iv(Decimal("0.004"))
    acc = IV2 * Iv(Fraction(3, 4)) * iv_pow(e0, IV_FOUR_THIRDS) * (Iv(Fraction(3, 4)) - iv_ln(e0))
    v_z_lo = (IV1 / SQRT_2).lo
    v_z_hi = (IV1 / SQRT_2).hi
    for j in range(60):
        va = Decimal("0.004") + (v_z_lo - Decimal("0.004")) * Decimal(j) / Decimal(60)
        vb = Decimal("0.004") + (v_z_lo - Decimal("0.004")) * Decimal(j + 1) / Decimal(60)
        acc = acc + iv_ln(IV1 / Iv(va).sqr() - IV1) * iv_pow(Iv(vb), IV_THIRD) * (Iv(vb) - Iv(va))
    e1 = Decimal("0.004")
    v_l1 = D1 - e1
    for j in range(60):
        va = v_z_hi + (v_l1 - v_z_hi) * Decimal(j) / Decimal(60)
        vb = v_z_hi + (v_l1 - v_z_hi) * Decimal(j + 1) / Decimal(60)
        acc = acc + (-iv_ln(IV1 / Iv(vb).sqr() - IV1)) * iv_pow(Iv(vb), IV_THIRD) * (Iv(vb) - Iv(va))
    c_v = (IV2 - Iv(e1)) / (IV1 + Iv(e1)).sqr()
    acc = acc + iv_pow(IV1 + Iv(e1), IV_THIRD) * IV2 * Iv(e1) * (IV1 - iv_ln(c_v * Iv(e1)))
    v_r1 = D1 + e1
    for lo_s, hi_s, ns in [(v_r1, Decimal("3.0"), 50), (Decimal("3.0"), V_cut, 60)]:
        for j in range(ns):
            va = lo_s + (hi_s - lo_s) * Decimal(j) / Decimal(ns)
            vb = lo_s + (hi_s - lo_s) * Decimal(j + 1) / Decimal(ns)
            acc = acc + (-iv_ln(IV1 - IV1 / Iv(va).sqr())) * iv_pow(Iv(vb), IV_THIRD) * (Iv(vb) - Iv(va))
    c_tail = Iv(V_cut).sqr() / (Iv(V_cut).sqr() - IV1)
    tail_small_1 = c_tail * (IV2 / SQRT_3) * Iv(Fraction(3, 2)) * iv_pow(Iv(V_cut), -IV_TWO_THIRDS)
    tail_small_2 = c_tail * iv_pow(IV2 * a_max, Iv(Fraction(5, 3))) * (PI / IV3) / a_max
    b0_lo = (IV1 - a_max.sqr()).sqrt()
    err_small = iv_pow(a_max, IV_TWO_THIRDS) * (IV1 + IV1 / b0_lo) / IV3
    J0_small_hi = ((IV2 / THREE_PI) * (acc * inv_sq_main + tail_small_1 + tail_small_2) + err_small).hi

    # Tight T2_small on (0, s0]: analytic on [0, 2*s0], geometrically graded Iv sum on [2*s0, pi]
    s0 = Iv(s0_dec)
    c_sm = IV1 / (IV1 - s0.sqr() / Iv(6))
    pref_a = (IV1 / PI) * iv_pow(c_sm, Iv(Fraction(10, 3)))
    t2_sm_a1 = (
        pref_a
        * (C_a / Iv(Fraction(4, 5)))
        * IV_HALF
        * iv_pow(s0, Iv(Fraction(1, 6)))
        * Iv(Fraction(30, 19))
        * iv_pow(IV2 * s0, Iv(Fraction(19, 30)))
    )
    t2_sm_a2 = pref_a * (IV3 * C_b) * iv_pow(s0, IV_THIRD) * Iv(Fraction(15, 4))
    sin_over_w_hi = IV2 * iv_pow(c_sm, IV_THIRD) * iv_pow(s0 * IV_HALF, IV_TWO_THIRDS)
    t_r_pts = [D2 * s0_dec]
    cur_t = D2 * s0_dec
    while cur_t < PI.lo:
        nxt = min(PI.lo, (cur_t * Decimal("1.18")).quantize(Decimal("0.0001"), rounding=ROUND_CEILING))
        t_r_pts.append(nxt)
        cur_t = nxt
    t2_rest = IV0
    for j in range(len(t_r_pts) - 1):
        ta_r, tb_r = t_r_pts[j], t_r_pts[j + 1]
        tb_iv = Iv(ta_r, tb_r)
        W_ub = Iv(Fraction(3, 2)) * iv_pow(tb_iv * IV_HALF, IV_FOUR_THIRDS)
        st2 = iv_sin(tb_iv * IV_HALF)
        sin_st2 = iv_sin(Iv(ta_r, tb_r + s0_dec) * IV_HALF)
        inv_sc = Iv(tb_r * D_HALF) / iv_sin(Iv(tb_r * D_HALF))
        p5 = iv_pow(Iv(ta_r), -IV_FIFTH)
        p3 = iv_pow(Iv(ta_r), -IV_TWO_THIRDS)
        t2_rest = t2_rest + (W_ub / (st2 * sin_st2)) * inv_sc * (
            (C_a / Iv(Fraction(4, 5))) * p5 + IV3 * C_b * p3
        ) * (Iv(tb_r) - Iv(ta_r))
    T2_small_hi = (t2_sm_a1 + t2_sm_a2 + (sin_over_w_hi / THREE_PI) * t2_rest).hi

    rho_hat_s0 = max(rho_small_hi, max(rb[3] for rb in rho_bounds if rb[0] < s0_dec))
    L_small = (Iv(rho_hat_s0) * rho_mult * Iv(J0_small_hi) + Iv(T2_small_hi)).hi
    print(
        f"[STEP 3] Small-s (0, {s0_dec}]: J0<={J0_small_hi:.5f}, T2<={T2_small_hi:.5f}, L_small<={L_small:.5f}",
        file=sys.stderr,
    )

    # Prebuild geometrically graded t-grid on [0.002, pi] for T2 on regular s-boxes
    t_cut = Decimal("0.002")
    t2_grid = [t_cut]
    cur_t = t_cut
    while cur_t < Decimal("0.3"):
        nxt = min(Decimal("0.3"), (cur_t * Decimal("1.25")).quantize(Decimal("0.0001"), rounding=ROUND_CEILING))
        t2_grid.append(nxt)
        cur_t = nxt
    for j in range(1, 25):
        t2_grid.append(Decimal("0.3") + (PI.lo - Decimal("0.3")) * Decimal(j) / Decimal(24))
    t2_cells = []
    for j in range(len(t2_grid) - 1):
        ta2, tb2 = t2_grid[j], t2_grid[j + 1]
        tb_iv = Iv(ta2, tb2)
        W_over_st2 = Iv(Fraction(3, 2)) * iv_pow(tb_iv * IV_HALF, IV_FOUR_THIRDS) / iv_sin(tb_iv * IV_HALF)
        tb5 = iv_pow(tb_iv, IV_FIFTH)
        tb3 = iv_pow(tb_iv, IV_THIRD)
        t2_cells.append((ta2, tb2, tb_iv, W_over_st2, tb5, tb3, Iv(tb2) - Iv(ta2)))

    # Clean graded s-grid on [s0_dec, pi] (~120 cells), with 1-level adaptive refinement if L_k > 0.93
    s_grid = [s0_dec]
    cur = s0_dec
    while cur < Decimal("0.3"):
        nxt = min(Decimal("0.3"), (cur * Decimal("1.06")).quantize(Decimal("0.0001"), rounding=ROUND_CEILING))
        s_grid.append(nxt)
        cur = nxt
    for j in range(1, 56):
        s_grid.append(Decimal("0.3") + Decimal("1.1") * Decimal(j) / Decimal(55))
    for j in range(1, 17):
        s_grid.append(Decimal("1.4") + Decimal("0.7") * Decimal(j) / Decimal(16))
    for j in range(1, 11):
        s_grid.append(Decimal("2.1") + (PI.lo - Decimal("2.1")) * Decimal(j) / Decimal(10))

    def eval_M0_pt(a_iv, b_iv, u_dec, use_cancel):
        x = iv_sin(Iv(u_dec) * IV_HALF)
        y = iv_cos(Iv(u_dec) * IV_HALF)
        if use_cancel:
            r_ax = (a_iv / x).sqr()
            t1 = iv_ln((IV1 - r_ax).abs())
            t2 = (-IV2) * (IV1 - b_iv) * iv_ln((IV1 + y) / x)
            t3 = IV2 * iv_ln(IV1 + (IV1 - b_iv) / (y + b_iv))
            return t1 + t2 + t3
        return b_iv * iv_ln((IV1 + y) / (IV1 - y)) + iv_ln((y - b_iv).abs() / (y + b_iv))

    def eval_s_cell(sa, sb, is_last):
        s_box = Iv(sa, PI.hi if is_last else sb)
        if is_last:
            a_box = Iv(iv_sin(Iv(sa) * IV_HALF).lo, D1)
            b_box = Iv(D0, iv_cos(Iv(sa) * IV_HALF).hi)
            sin_s_hi = iv_sin(Iv(sa)).hi
        else:
            a_box = iv_sin(s_box * IV_HALF)
            b_box = iv_cos(s_box * IV_HALF)
            sin_s_hi = iv_sin(s_box).hi

        w_s_lo = iv_pow(a_box, IV_THIRD).lo
        rho_hat_k = max(rb[3] for rb in rho_bounds if rb[1] >= sa and rb[0] <= sb)
        rho_k_hi = (Iv(rho_hat_k) * rho_mult).hi
        use_cancel = (not is_last) and (b_box.lo >= Decimal("0.2"))

        # --- Tight J0 on s_box using exact monotonicity of M_0(s, u) ---
        u0 = min(Decimal("0.002"), (sa * Decimal("0.02")).quantize(Decimal("0.000001"), rounding=ROUND_CEILING))
        u0_iv = Iv(u0)
        c_yb0 = iv_cos(u0_iv * IV_HALF) - b_box.hi
        assert c_yb0.lo > D0
        j0_acc = (
            Iv(Fraction(3, 4))
            * iv_pow(u0_iv, IV_FOUR_THIRDS)
            * inv_2_third
            * (b_box.hi * IV2 * (iv_ln(IV4 / u0_iv) + Iv(Fraction(3, 4))) + iv_ln(IV2 / c_yb0))
        )

        delta = min(
            Decimal("0.0015"),
            ((sb - sa) * Decimal("0.2")).quantize(Decimal("0.000001"), rounding=ROUND_CEILING),
            (sa * Decimal("0.015")).quantize(Decimal("0.000001"), rounding=ROUND_CEILING),
        )
        if delta < Decimal("0.00005"):
            delta = Decimal("0.00005")
        uL = max(u0, sa - delta)
        uR = min(PI.lo, (PI.lo if is_last else sb) + delta)
        len_band = (Iv(PI.hi) if is_last else Iv(uR)) - Iv(uL)
        sin_uR_w = iv_pow(iv_sin(Iv(uR) * IV_HALF), IV_THIRD) if uR < PI_HALF.lo else IV1
        if not use_cancel:
            y_uL = iv_cos(Iv(uL) * IV_HALF)
            term_b_hi = b_box.hi * iv_ln((IV1 + y_uL) / (IV1 - y_uL))
            c_lip = Iv(Decimal("0.49")) * iv_sin((Iv(uL) + Iv(sa)) * Iv(Fraction(1, 4)))
            log_band_hi = len_band * (iv_ln(IV2) + IV1 - iv_ln(c_lip * len_band * IV_HALF))
            j0_acc = j0_acc + sin_uR_w * (len_band * term_b_hi + log_band_hi)
        else:
            xL = iv_sin(Iv(uL) * IV_HALF)
            xR = iv_sin(Iv(uR) * IV_HALF)
            yL = iv_cos(Iv(uL) * IV_HALF)
            yR = iv_cos(Iv(uR) * IV_HALF)
            c_x = Iv(Decimal("0.49")) * iv_cos((Iv(uR) + Iv(sb)) * Iv(Fraction(1, 4)))
            c_ratio = c_x * (Iv(a_box.lo) + xL) / xR.sqr()
            assert (Iv(a_box.hi) / xL).sqr().hi < D2
            log_1 = len_band * (IV1 - iv_ln(c_ratio * len_band * IV_HALF))
            err_2 = IV2 * (IV1 - Iv(b_box.lo)) * iv_ln((IV1 + yL) / xL)
            err_3 = IV2 * iv_ln(IV1 + (IV1 - Iv(b_box.lo)) / (yR + Iv(b_box.lo)))
            j0_acc = j0_acc + sin_uR_w * (log_1 + len_band * (err_2 + err_3))

        # Left side [u0, uL]: M_0(s, u) is strictly decreasing in u for all u < s,
        # so on [ua, ub], |M_0(s, u)| <= max(|M_0(s_box, ua)|, |M_0(s_box, ub)|).
        if uL > u0:
            u_mid = (u0 + uL) * D_HALF
            pts_L = [u0]
            cur_u = u0
            while cur_u < u_mid:
                nxt_u = min(u_mid, (cur_u * Decimal("1.18")).quantize(Decimal("0.00001"), rounding=ROUND_CEILING))
                if nxt_u <= cur_u:
                    nxt_u = u_mid
                pts_L.append(nxt_u)
                cur_u = nxt_u
            pts_L2 = [uL]
            cur_u = uL
            while cur_u > u_mid:
                step_u = max(Decimal("0.0005"), (sa - cur_u) * Decimal("0.14"))
                nxt_u = max(u_mid, (cur_u - step_u).quantize(Decimal("0.00001"), rounding=ROUND_FLOOR))
                if nxt_u >= cur_u:
                    nxt_u = u_mid
                pts_L2.append(nxt_u)
                cur_u = nxt_u
            pts_L2.reverse()
            pts_L = pts_L + pts_L2[1:]
            vals_L = [eval_M0_pt(a_box, b_box, pt, use_cancel).abs().hi for pt in pts_L]
            for j in range(len(pts_L) - 1):
                m_hi = vals_L[j] if vals_L[j] >= vals_L[j + 1] else vals_L[j + 1]
                w_hi = iv_pow(iv_sin(Iv(pts_L[j + 1]) * IV_HALF), IV_THIRD).hi
                j0_acc = j0_acc + Iv(m_hi) * Iv(w_hi) * (Iv(pts_L[j + 1]) - Iv(pts_L[j]))

        # Right side [uR, pi]: for u > s, |M_0(s, u)| = -M_0(s, u) is strictly decreasing in u
        # AND strictly increasing in s, so on [sa, sb] x [ua, ub], |M_0(s, u)| <= -M_0(sb, ua)!
        if PI.lo > uR:
            a_sb = iv_sin(Iv(sb) * IV_HALF)
            b_sb = iv_cos(Iv(sb) * IV_HALF)
            pts_R = [uR]
            cur_u = uR
            while cur_u < PI.lo:
                step_u = max(Decimal("0.0005"), (cur_u - sb) * Decimal("0.10"))
                nxt_u = min(PI.lo, (cur_u + step_u).quantize(Decimal("0.00001"), rounding=ROUND_CEILING))
                if nxt_u <= cur_u:
                    nxt_u = PI.lo
                pts_R.append(nxt_u)
                cur_u = nxt_u
            for j in range(len(pts_R) - 1):
                ua, ub = pts_R[j], pts_R[j + 1]
                m_iv = -eval_M0_pt(a_sb, b_sb, ua, use_cancel)
                assert m_iv.lo >= D0 or m_iv.hi > D0
                ub_end = PI.hi if j == len(pts_R) - 2 else ub
                w_hi = D1 if j == len(pts_R) - 2 else iv_pow(iv_sin(Iv(ub) * IV_HALF), IV_THIRD).hi
                j0_acc = j0_acc + Iv(m_iv.hi) * Iv(w_hi) * (Iv(ub_end) - Iv(ua))

        J0_k_hi = (j0_acc / (THREE_PI * iv_pow(Iv(a_box.lo), IV_FOUR_THIRDS))).hi

        # --- Tight T2 on s_box ---
        tc_iv = Iv(t_cut)
        t2_acc = (
            Iv(Fraction(3, 2))
            * inv_2_third
            * IV_HALF
            * (PI * Iv(sin_s_hi) / iv_sin(Iv(sa) * IV_HALF))
            * PI_HALF
            * (
                (C_a / Iv(Fraction(4, 5))) * iv_pow(Iv(sa), -IV_FIFTH)
                + IV3 * C_b * iv_pow(Iv(sa), -IV_TWO_THIRDS)
            )
            * Iv(Fraction(3, 4))
            * iv_pow(tc_iv, IV_FOUR_THIRDS)
        )
        s_a5 = iv_pow(s_box, IV_FIFTH)
        s_a3 = iv_pow(s_box, IV_THIRD)
        a5l, a5h = s_a5.lo, s_a5.hi
        for ta2, tb2, tb_iv, W_over_st2, tb5, tb3, dt2 in t2_cells:
            if sa >= PI_HALF.hi:
                ratio_sin = IV2 * a_box.hi
            else:
                ratio_sin = Iv(sin_s_hi) / iv_sin((s_box + tb_iv) * IV_HALF)
            u_max = (tb_iv - s_box).abs().hi * D_HALF
            inv_sc = IV1 if u_max <= Decimal("1e-9") else Iv(u_max) / iv_sin(Iv(u_max))
            b5l, b5h = tb5.lo, tb5.hi
            num5 = (Iv(a5h) + Iv(b5h)) * (Iv(a5h).sqr() + Iv(b5h).sqr())
            den5 = (
                Iv(a5l).sqr().sqr()
                + Iv(a5l) * Iv(a5l).sqr() * Iv(b5l)
                + Iv(a5l).sqr() * Iv(b5l).sqr()
                + Iv(a5l) * Iv(b5l) * Iv(b5l).sqr()
                + Iv(b5l).sqr().sqr()
            )
            poly5 = num5 / den5
            poly3 = IV1 / (Iv(s_a3.lo).sqr() + Iv(s_a3.lo) * Iv(tb3.lo) + Iv(tb3.lo).sqr())
            t2_acc = t2_acc + W_over_st2 * ratio_sin * inv_sc * (
                (C_a / Iv(Fraction(4, 5))) * poly5 + IV3 * C_b * poly3
            ) * dt2

        T2_k_hi = (t2_acc / (THREE_PI * Iv(w_s_lo))).hi
        return (Iv(rho_k_hi) * Iv(J0_k_hi) + Iv(T2_k_hi)).hi

    L_target = Decimal("0.93")
    L_max = L_small
    worst_cell = (D0, s0_dec)
    n_evals = 0
    stack = [(s_grid[k], s_grid[k + 1], k == len(s_grid) - 2, 0) for k in range(len(s_grid) - 1)]
    while stack:
        sa, sb, is_last, depth = stack.pop()
        n_evals += 1
        L_k = eval_s_cell(sa, sb, is_last)
        if L_k > L_target and depth < 1:
            sm = ((sa + sb) * D_HALF).quantize(Decimal("0.0000001"), rounding=ROUND_CEILING)
            if sa < sm < sb:
                stack.append((sa, sm, False, depth + 1))
                stack.append((sm, sb, is_last, depth + 1))
                continue
        if L_k > L_max:
            L_max = L_k
            worst_cell = (sa, sb)

    print(
        f"[STEP 3] Global certified contraction constant L <= {L_max:.6f} at [{worst_cell[0]}, {worst_cell[1]}] ({n_evals} evals) in {time.time()-t_start:.2f}s",
        file=sys.stderr,
    )
    return L_max


# ---------------------------------------------------------------------------
# 7. Step 4: Certified Enclosure of Steepness H / lambda on B_{1/3}(theta_hat, R_*)
# ---------------------------------------------------------------------------
def certify_steepness(R_star_dec, S_pi_hat):
    t_start = time.time()
    R_star = Iv(R_star_dec)

    # Denominator: int_0^pi cos(theta_*(s)) * S[theta_*](s)^{-1/3} ds
    # Split into [0, s_start] (analytic) and [s_start, PI_DEC] (2nd-order midpoint rule for
    # F_hat(s) = cos(theta_hat(s)) * S_hat(s)^{-1/3} + Lipschitz perturbation bound from R_*).
    # Simultaneously accumulate a tight bound dS_cur >= |S[theta_*](s) - S[theta_hat](s)|!
    n_x = 180
    x0 = Decimal("0.04")
    PI_DEC = PI.lo
    s_start = PI_DEC * (x0 ** 3)
    s0_exact = Iv(s_start)
    S_cur, _, _, _, _ = small_t_analytic_bounds(s_start)
    d_th_0 = (A1_IV.abs() + A2_IV.abs() * iv_pow(s0_exact, MU1) + iv_pow(s0_exact, TWO_MU1)) * iv_pow(s0_exact, MU1) + R_star * iv_pow(s0_exact, IV_THIRD)
    th_0_box = PI / IV6 + Iv(-d_th_0.hi, d_th_0.hi)
    R_0_box = Iv(PI_DEC) * iv_sin(th_0_box)
    den = (IV3 * Iv(PI_DEC)) * iv_cos(th_0_box) * iv_pow(R_0_box, -IV_THIRD) * (Iv(x0).sqr() * IV_HALF)
    dS_cur = (Iv(Fraction(3, 4)) * R_star * s0_exact * iv_pow(s0_exact * IV_HALF, IV_THIRD)).hi

    inv_24 = Iv(Fraction(1, 24))
    inv_8 = Iv(Fraction(1, 8))
    inv_48 = Iv(Fraction(1, 48))
    c_4_9 = Iv(Fraction(4, 9))
    xs = [x0 + (D1 - x0) * Decimal(i) / Decimal(n_x) for i in range(n_x + 1)]
    for i in range(n_x):
        xa, xb = xs[i], xs[i + 1]
        sa = PI_DEC * (xa ** 3)
        sb = PI_DEC * (xb ** 3)
        hs = Iv(sb) - Iv(sa)
        sm = (sa + sb) * D_HALF
        th_sm, dth_sm, _, _, _, _ = eval_hat_all(Iv(sm))
        th_sb, dth_sb, ddth_sb, _, _, _ = eval_hat_all(Iv(sa, sb))
        s_sm, c_sm = iv_sin_cos(th_sm)
        s_sb, c_sb = iv_sin_cos(th_sb)
        dd_sin = ddth_sb * c_sb - dth_sb.sqr() * s_sb

        S_prev = S_cur
        S_tm = S_prev + (hs * IV_HALF) * s_sm - (hs.sqr() * inv_8) * (dth_sm * c_sm) + (hs * hs.sqr() * inv_48) * dd_sin
        dS = hs * s_sm + hs * hs.sqr() * inv_24 * dd_sin
        S_next = S_prev + dS
        S_hat_box = Iv(S_prev.lo, S_next.hi)
        S_cur = S_next

        # 2nd-order midpoint quadrature for F_hat(s) = cos(theta_hat(s)) * S_hat(s)^{-1/3}:
        # F_hat'' = (-th2*sn - th1^2*c)*S^{-1/3} + (1/3)*th1*(2*sn^2 - c^2)*S^{-4/3} + (4/9)*c*sn^2*S^{-7/3}
        F_hat_m = c_sm * iv_pow(S_tm, -IV_THIRD)
        S_m13 = iv_pow(S_hat_box, -IV_THIRD)
        S_m43 = S_m13 / S_hat_box
        S_m73 = S_m43 / S_hat_box
        F_dd = (
            ((-ddth_sb) * s_sb - dth_sb.sqr() * c_sb) * S_m13
            + IV_THIRD * dth_sb * (IV2 * s_sb.sqr() - c_sb.sqr()) * S_m43
            + c_4_9 * c_sb * s_sb.sqr() * S_m73
        )
        int_F_hat = hs * F_hat_m + hs * hs.sqr() * inv_24 * F_dd

        # Tight cumulative bound on |S[theta_*](s) - S[theta_hat](s)| over [sa, sb]:
        s_box = Iv(sa, sb)
        w_s_hi = iv_pow(iv_sin(s_box * IV_HALF), IV_THIRD).hi
        dth_star = (R_star * Iv(w_s_hi)).hi
        th_star_box = th_sb + Iv(-dth_star, dth_star)
        dS_step = (hs * iv_cos(th_star_box).abs() * Iv(dth_star)).hi
        dS_cur_next = C_HI.add(dS_cur, dS_step)
        S_star_min = C_LO.subtract(S_hat_box.lo, dS_cur_next)
        assert S_star_min > D0

        # Perturbation |F[theta_*] - F[theta_hat]| <= sin(|th_star|)*dth_star * S_star_min^{-1/3}
        #                                           + (1/3)*|cos(th_hat)| * S_star_min^{-4/3} * dS_cur_next
        S_min_m13 = iv_pow(Iv(S_star_min), -IV_THIRD)
        S_min_m43 = S_min_m13 / Iv(S_star_min)
        err_F = (
            iv_sin(th_star_box).abs() * Iv(dth_star) * S_min_m13
            + IV_THIRD * c_sb.abs() * S_min_m43 * Iv(dS_cur_next)
        ) * hs
        den = den + int_F_hat + Iv(-err_F.hi, err_F.hi)
        dS_cur = dS_cur_next

    # Tiny tail [PI_DEC, PI.hi] of length <= 1e-21
    tail_len = C_HI.subtract(PI.hi, PI_DEC)
    den = den + Iv(D0, C_HI.multiply(D2, tail_len))
    dS_pi_hi = C_HI.add(dS_cur, C_HI.multiply(R_star_dec, tail_len))

    # Numerator: (3/4) * S[theta_*](pi)^{2/3}
    S_pi_star = S_pi_hat + Iv(-dS_pi_hi, dS_pi_hi)
    num = Iv(Fraction(3, 4)) * iv_pow(S_pi_star, IV_TWO_THIRDS)

    steep = num / den
    print(
        f"[STEP 4] dS_pi<={dS_pi_hi:.3e}, H/lambda in [{steep.lo}, {steep.hi}] (w={steep.hi-steep.lo:.3e}) in {time.time()-t_start:.2f}s",
        file=sys.stderr,
    )
    return steep


def self_test():
    assert Decimal("3.1415926535897932") < PI.lo < PI.hi < Decimal("3.1415926535897933")
    e2 = iv_exp(iv_ln(IV2))
    assert e2.lo <= D2 <= e2.hi
    s1, c1 = iv_sin_cos(Iv(Decimal("2.3")))
    sc = s1.sqr() + c1.sqr()
    assert sc.lo <= D1 <= sc.hi


def main():
    t_all = time.time()
    self_test()
    t0_dec = Decimal("0.001")
    S_t0, d0_sm, d1_sm, C_rho_sm, rho_sm_hi = small_t_analytic_bounds(t0_dec)
    print(
        f"[STEP 1] Small-t [0, {t0_dec}]: d0<={d0_sm:.3e}, d1<={d1_sm:.3e}, C_rho<={C_rho_sm:.5f}, rho<={rho_sm_hi:.5f}",
        file=sys.stderr,
    )
    ts, S_nodes, d0_reg, d1_reg, C_rho_reg, rho_bounds = scan_regular_region(t0_dec, S_t0)
    d0 = max(d0_sm, d0_reg)
    d1 = max(d1_sm, d1_reg)
    C_rho = max(C_rho_sm, C_rho_reg)
    eps_res = weighted_hilbert_bound(d0, d1)
    print(f"[STEP 2] Global d0<={d0:.3e}, d1<={d1:.3e} => weighted residual eps<={eps_res:.3e}", file=sys.stderr)

    # Choose ball radius R = 16 * eps_res (rounded up cleanly)
    R_cand = C_HI.multiply(eps_res, Decimal("16"))
    L = certify_contraction(R_cand, C_rho, rho_bounds, rho_sm_hi, t0_dec)
    assert L < D1, f"Contraction failed: L={L} >= 1"
    R_star = C_HI.divide(eps_res, C_LO.subtract(D1, L))
    assert R_star <= R_cand, f"Self-mapping failed: R_star={R_star} > R_cand={R_cand}"
    print(f"[STEP 3] BANACH CONTRACTION VERIFIED: L<={L:.6f} < 1, R_*<={R_star:.3e} <= R={R_cand:.3e}!", file=sys.stderr)

    # S_hat(pi): S_nodes[-1] is at PI.lo; add tiny sliver [PI.lo, PI.hi] where 0 <= sin(theta_hat) <= 1e-6!
    S_pi_hat = S_nodes[-1] + Iv(D0, C_HI.subtract(PI.hi, PI.lo))
    steep = certify_steepness(R_star, S_pi_hat)

    q_fmt = Decimal("0.000000001")
    lo_out = steep.lo.quantize(q_fmt, rounding=ROUND_FLOOR)
    hi_out = steep.hi.quantize(q_fmt, rounding=ROUND_CEILING)
    assert Fraction(lo_out) <= Fraction(steep.lo) < Fraction(steep.hi) <= Fraction(hi_out)
    print(
        f"[DONE] H/lambda in [{lo_out}, {hi_out}], width = {hi_out - lo_out} in {time.time() - t_all:.2f}s",
        file=sys.stderr,
    )
    print(json.dumps({"interval": [str(lo_out), str(hi_out)]}))


if __name__ == "__main__":
    main()
