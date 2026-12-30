#!/usr/bin/env python3
"""
Certified two-sided enclosure for the ground-state energy density P_* of the
Sherrington-Kirkpatrick spin glass (the Parisi constant):

    P_* = lim_{N -> inf} (1/N) max_{sigma in {-1,+1}^N} N^{-1/2} sum_{i<j} g_{ij} sigma_i sigma_j.

All floating-point approximations and libm transcendental functions are avoided:
every bound is computed in outward-rounded IEEE-754-2008 Decimal interval arithmetic
(ROUND_FLOOR / ROUND_CEILING, prec=20) with proved series / continued-fraction
enclosures for pi, exp, ln, sin, cos, erf, erfc.

Part 1 (Certified Lower Bound):
  By Auffinger-Chen's zero-temperature Parisi formula P_* = inf_{gamma} P(gamma)
  and its stochastic control representation (proved directly via Ito's formula),
  for any continuous martingale M_t in [-1, 1] on [0, T] with M_0 = 0, |M_T| = 1 a.s.,
  and dM_t = sigma_t dW_t, time-changing by s = E[M_t^2] yields:
      P_* >= int_0^T E[sigma_t] * sqrt(E[sigma_t^2]) dt.
  Choosing the Doob h-transform with rho(z) = cosh(z) at T = 3/2 gives an explicit
  elementary positive integrand (zero PDE discretization), enclosed below via
  singularity-free changes of variables and 2nd-order interval Taylor (Jet2)
  midpoint quadrature.

Part 2 (Certified Upper Bound):
  By Guerra's interpolation / Auffinger-Chen's T=0 Parisi formula, P_* <= P(gamma)
  for any explicit step function gamma. We take a 6-step RSB function gamma at T=0.
  Because Phi_gamma(t, x) is even, convex, and 1-Lipschitz, and the Cole-Hopf step
  operator is monotone, replacing Phi_gamma at each step by its piecewise-linear
  chord upper envelope (with exact slope-1 tails to +/-inf) gives an exact closed-form
  analytic upper bound with zero truncation or quadrature error.

Prints {"interval": [lo_str, hi_str]} (exact rational decimal strings) on stdout.
"""

import json
import math
import sys
import time
from decimal import Context, Decimal, ROUND_CEILING, ROUND_FLOOR
from fractions import Fraction

# ---------------------------------------------------------------------------
# 1. Rigorous Outward-Rounded Decimal Interval Arithmetic (pure stdlib)
# ---------------------------------------------------------------------------
PREC = 20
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
            if not isinstance(o, (int, Decimal, Fraction)):
                return NotImplemented
            o = Iv(o)
        return Iv(C_LO.add(self.lo, o.lo), C_HI.add(self.hi, o.hi))

    __radd__ = __add__

    def __sub__(self, o):
        if not isinstance(o, Iv):
            if not isinstance(o, (int, Decimal, Fraction)):
                return NotImplemented
            o = Iv(o)
        return Iv(C_LO.subtract(self.lo, o.hi), C_HI.subtract(self.hi, o.lo))

    def __rsub__(self, o):
        if not isinstance(o, (Iv, int, Decimal, Fraction)):
            return NotImplemented
        return Iv(o).__sub__(self)

    def __neg__(self):
        return Iv(-self.hi, -self.lo)

    def __mul__(self, o):
        if not isinstance(o, Iv):
            if not isinstance(o, (int, Decimal, Fraction)):
                return NotImplemented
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
        p1_lo = C_LO.multiply(a, c)
        p1_hi = C_HI.multiply(a, c)
        p2_lo = C_LO.multiply(a, d)
        p2_hi = C_HI.multiply(a, d)
        p3_lo = C_LO.multiply(b, c)
        p3_hi = C_HI.multiply(b, c)
        p4_lo = C_LO.multiply(b, d)
        p4_hi = C_HI.multiply(b, d)
        return Iv(min(p1_lo, p2_lo, p3_lo, p4_lo), max(p1_hi, p2_hi, p3_hi, p4_hi))

    __rmul__ = __mul__

    def __truediv__(self, o):
        if not isinstance(o, Iv):
            if not isinstance(o, (int, Decimal, Fraction)):
                return NotImplemented
            o = Iv(o)
        if o.lo <= D0 <= o.hi:
            raise ZeroDivisionError(f"Division by interval containing 0: {o}")
        inv = Iv(C_LO.divide(D1, o.hi), C_HI.divide(D1, o.lo))
        return self * inv

    def __rtruediv__(self, o):
        if not isinstance(o, (Iv, int, Decimal, Fraction)):
            return NotImplemented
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
            raise ValueError(f"sqrt of negative interval: {self}")
        return Iv(C_LO.sqrt(self.lo), C_HI.sqrt(self.hi))


IV0 = Iv(0)
IV1 = Iv(1)
IV2 = Iv(2)
IV_HALF = Iv(D_HALF)
IV_QUARTER = Iv(Decimal("0.25"))


def iv_atan_inv(q_int, n_terms=18):
    """Alternating Taylor bracket for atan(1/q_int), q_int >= 2."""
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


# Proved constants via Machin's identity: pi = 16*atan(1/5) - 4*atan(1/239)
PI = Iv(16) * iv_atan_inv(5, 18) - Iv(4) * iv_atan_inv(239, 8)
SQRT_PI = PI.sqrt()
SQRT_2 = IV2.sqrt()
SQRT_3 = Iv(3).sqrt()
SQRT_T = Iv(Fraction(3, 2)).sqrt()
SQRT_2PI = (IV2 * PI).sqrt()
INV_SQRT_PI = IV1 / SQRT_PI
INV_SQRT_2 = IV1 / SQRT_2
TWO_OVER_SQRT_PI = IV2 * INV_SQRT_PI
INV_SQRT_2PI = IV1 / SQRT_2PI
INV_2SQRT_PI = IV_HALF * INV_SQRT_PI
T_IV = Iv(Fraction(3, 2))

_EXP_N = 15
_INV_FACT = [Iv(Fraction(1, math.factorial(k))) for k in range(_EXP_N + 1)]
# For |r| <= 1/4: |sum_{n>=16} r^n / n!| <= (1/4)^16 / (16! * (1 - 1/68)) < 1.13e-23 < 2e-23
_EXP_REM = Decimal("2e-23")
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
        raise ValueError(f"ln of non-positive: {x_dec}")
    k = 0
    y = Iv(x_dec)
    lo_b, hi_b = Decimal("0.875"), Decimal("1.125")
    while y.lo < lo_b or y.hi > hi_b:
        y = y.sqrt()
        k += 1
    u = (y - IV1) / (y + IV1)
    u2 = u * u
    # |u| <= 1/15 => 2 * sum_{n>=10} |u|^{2n+1}/(2n+1) <= 2*(1/15)^21 / (21*(1-1/225)) < 2e-26 < 1e-24
    s = IV0
    pw = u
    for n in range(10):
        s = s + pw / Iv(2 * n + 1)
        pw = pw * u2
    s = s * IV2
    rem = Decimal("1e-24")
    s = Iv(C_LO.subtract(s.lo, rem), C_HI.add(s.hi, rem))
    if k > 0:
        s = s * Iv(1 << k)
    return s


def iv_ln(x):
    if not isinstance(x, Iv):
        x = Iv(x)
    if x.lo <= D0:
        raise ValueError(f"ln of non-positive interval: {x}")
    if x.lo == x.hi:
        return _ln_dec(x.lo)
    return Iv(_ln_dec(x.lo).lo, _ln_dec(x.hi).hi)


def _sin_cos_dec(x_dec):
    # Valid for x_dec in [0, pi/2]: alternating Taylor terms strictly decrease for k >= 1.
    x = Iv(x_dec)
    x2 = x * x
    s_lo = IV0
    s_hi = IV0
    c_lo = IV0
    c_hi = IV0
    t_s = x
    t_c = IV1
    for k in range(20):
        if k % 2 == 0:
            s_hi = s_lo + t_s
            c_hi = c_lo + t_c
        else:
            s_lo = s_hi - t_s
            c_lo = c_hi - t_c
        t_s = t_s * x2 / Iv((2 * k + 2) * (2 * k + 3))
        t_c = t_c * x2 / Iv((2 * k + 1) * (2 * k + 2))
    return Iv(s_lo.lo, s_hi.hi), Iv(c_lo.lo, c_hi.hi)


def iv_sin(x):
    if not isinstance(x, Iv):
        x = Iv(x)
    assert D0 <= x.lo and x.hi <= C_LO.multiply(PI.lo, D_HALF)
    if x.lo == x.hi:
        return _sin_cos_dec(x.lo)[0]
    return Iv(_sin_cos_dec(x.lo)[0].lo, _sin_cos_dec(x.hi)[0].hi)


def iv_cos(x):
    if not isinstance(x, Iv):
        x = Iv(x)
    assert D0 <= x.lo and x.hi <= C_LO.multiply(PI.lo, D_HALF)
    if x.lo == x.hi:
        return _sin_cos_dec(x.lo)[1]
    return Iv(_sin_cos_dec(x.hi)[1].lo, _sin_cos_dec(x.lo)[1].hi)


_HALF_CF_COEFFS = [Iv(Fraction(k, 2)) for k in range(45)]


def _erf_erfc_pos_dec(x_dec):
    if x_dec == D0:
        return IV0, IV1
    x = Iv(x_dec)
    x2 = x.sqr()
    if x_dec <= Decimal("3.2"):
        # Positive Kummer series: erf(x) = (2/sqrt(pi)) * exp(-x^2) * sum_{n>=0} (2x^2)^n x / (2n+1)!!
        two_x2 = x2 * IV2
        term = x
        s = term
        n = 0
        while True:
            n += 1
            term = term * two_x2 / Iv(2 * n + 1)
            s = s + term
            if n >= 6:
                r_hi = C_HI.divide(two_x2.hi, Decimal(2 * n + 3))
                if r_hi < D_HALF:
                    rem_hi = C_HI.divide(C_HI.multiply(term.hi, r_hi), C_LO.subtract(D1, r_hi))
                    if rem_hi < Decimal("1e-18"):
                        s = Iv(s.lo, C_HI.add(s.hi, rem_hi))
                        break
        erf_iv = TWO_OVER_SQRT_PI * iv_exp(-x2) * s
        erf_iv = Iv(max(D0, erf_iv.lo), min(D1, erf_iv.hi))
        erfc_iv = IV1 - erf_iv
        return erf_iv, Iv(max(D0, erfc_iv.lo), min(D1, erfc_iv.hi))
    else:
        # Laplace continued fraction for sqrt(pi)*exp(x^2)*erfc(x):
        # positive elements => even convergents strictly below, odd strictly above.
        m = 20 if x_dec < Decimal("5.5") else 12
        tail_lo = IV0
        for k in range(2 * m - 1, 0, -1):
            tail_lo = _HALF_CF_COEFFS[k] / (x + tail_lo)
        cf_lo = IV1 / (x + tail_lo)
        tail_hi = IV0
        for k in range(2 * m - 2, 0, -1):
            tail_hi = _HALF_CF_COEFFS[k] / (x + tail_hi)
        cf_hi = IV1 / (x + tail_hi)
        cf = Iv(cf_lo.lo, cf_hi.hi)
        erfc_iv = INV_SQRT_PI * iv_exp(-x2) * cf
        erfc_iv = Iv(max(D0, erfc_iv.lo), min(D1, erfc_iv.hi))
        erf_iv = IV1 - erfc_iv
        return Iv(max(D0, erf_iv.lo), min(D1, erf_iv.hi)), erfc_iv


def _erf_dec(x_dec):
    return _erf_erfc_pos_dec(x_dec)[0] if x_dec >= D0 else -_erf_erfc_pos_dec(-x_dec)[0]


def _erfc_dec(x_dec):
    return _erf_erfc_pos_dec(x_dec)[1] if x_dec >= D0 else IV2 - _erf_erfc_pos_dec(-x_dec)[1]


def iv_erf(x):
    if not isinstance(x, Iv):
        x = Iv(x)
    if x.lo == x.hi:
        return _erf_dec(x.lo)
    return Iv(_erf_dec(x.lo).lo, _erf_dec(x.hi).hi)


def iv_erfc(x):
    if not isinstance(x, Iv):
        x = Iv(x)
    if x.lo == x.hi:
        return _erfc_dec(x.lo)
    return Iv(_erfc_dec(x.hi).lo, _erfc_dec(x.lo).hi)


def iv_Phi(x):
    if not isinstance(x, Iv):
        x = Iv(x)
    return IV_HALF * iv_erfc((-x) * INV_SQRT_2)


# ---------------------------------------------------------------------------
# 2. 2nd-Order Taylor Jet over Iv (for rigorous midpoint rule remainder)
# ---------------------------------------------------------------------------
class Jet2:
    __slots__ = ("v", "d1", "d2")

    def __init__(self, v, d1=IV0, d2=IV0):
        self.v = v if isinstance(v, Iv) else Iv(v)
        self.d1 = d1 if isinstance(d1, Iv) else Iv(d1)
        self.d2 = d2 if isinstance(d2, Iv) else Iv(d2)

    def __add__(self, o):
        if not isinstance(o, Jet2):
            return Jet2(self.v + o, self.d1, self.d2)
        return Jet2(self.v + o.v, self.d1 + o.d1, self.d2 + o.d2)

    __radd__ = __add__

    def __sub__(self, o):
        if not isinstance(o, Jet2):
            return Jet2(self.v - o, self.d1, self.d2)
        return Jet2(self.v - o.v, self.d1 - o.d1, self.d2 - o.d2)

    def __rsub__(self, o):
        return Jet2(Iv(o) - self.v, -self.d1, -self.d2)

    def __neg__(self):
        return Jet2(-self.v, -self.d1, -self.d2)

    def __mul__(self, o):
        if not isinstance(o, Jet2):
            c = o if isinstance(o, Iv) else Iv(o)
            return Jet2(self.v * c, self.d1 * c, self.d2 * c)
        return Jet2(
            self.v * o.v,
            self.d1 * o.v + self.v * o.d1,
            self.d2 * o.v + IV2 * self.d1 * o.d1 + self.v * o.d2,
        )

    __rmul__ = __mul__

    def inv(self):
        r = IV1 / self.v
        r2 = r.sqr()
        return Jet2(r, -self.d1 * r2, (IV2 * self.d1.sqr() - self.v * self.d2) * r2 * r)

    def sqr(self):
        return Jet2(self.v.sqr(), IV2 * self.v * self.d1, IV2 * (self.d1.sqr() + self.v * self.d2))

    def sqrt(self):
        s = self.v.sqrt()
        inv_s = IV1 / s
        d1 = IV_HALF * self.d1 * inv_s
        d2 = (IV_HALF * self.d2 - IV_QUARTER * self.d1.sqr() / self.v) * inv_s
        return Jet2(s, d1, d2)

    def exp(self):
        e = iv_exp(self.v)
        return Jet2(e, e * self.d1, e * (self.d2 + self.d1.sqr()))

    def sin(self):
        s = iv_sin(self.v)
        c = iv_cos(self.v)
        return Jet2(s, c * self.d1, c * self.d2 - s * self.d1.sqr())

    def cos(self):
        s = iv_sin(self.v)
        c = iv_cos(self.v)
        return Jet2(c, -s * self.d1, -s * self.d2 - c * self.d1.sqr())

    def cosh(self):
        ep = iv_exp(self.v)
        em = iv_exp(-self.v)
        ch = IV_HALF * (ep + em)
        sh = IV_HALF * (ep - em)
        return Jet2(ch, sh * self.d1, sh * self.d2 + ch * self.d1.sqr())

    def erf(self):
        ev = iv_erf(self.v)
        g = TWO_OVER_SQRT_PI * iv_exp(-self.v.sqr())
        return Jet2(ev, g * self.d1, g * (self.d2 - IV2 * self.v * self.d1.sqr()))


# ---------------------------------------------------------------------------
# 3. Part 1: Certified Lower Bound via Martingale Duality (rho=cosh, T=3/2)
# ---------------------------------------------------------------------------
def _eval_half1(sin_j, cos_j, u_j):
    """theta in [0, pi/4]: z = sqrt(2*t)*u = sqrt(3)*sin(theta)*u."""
    s2t = sin_j * SQRT_3
    st_over_2 = s2t * IV_HALF
    s2tau = cos_j * SQRT_3
    inv_s2tau = s2tau.inv()
    tau_j = cos_j.sqr() * T_IV
    z_j = s2t * u_j

    erf_diff = ((z_j + tau_j) * inv_s2tau).erf() - ((z_j - tau_j) * inv_s2tau).erf()
    inv_ch = z_j.cosh().inv()
    inv_ch2 = inv_ch.sqr()

    term1 = IV_HALF * erf_diff * inv_ch2
    exp_arg2 = -(z_j.sqr() * (IV2 * tau_j).inv() + IV_HALF * tau_j)
    term2 = TWO_OVER_SQRT_PI * inv_s2tau * exp_arg2.exp() * inv_ch
    sigma = term1 + term2

    e_m = (-(u_j - st_over_2).sqr()).exp()
    e_p = (-(u_j + st_over_2).sqr()).exp()
    pz_dz = INV_2SQRT_PI * (e_m + e_p)
    return sigma * pz_dz, sigma.sqr() * pz_dz


def _eval_half2_r1(sin_j, cos_j, u_j):
    """theta in [pi/4, pi/2 - eps], Region 1: z = sqrt(2*tau)*u = sqrt(3)*cos(theta)*u."""
    s2tau = cos_j * SQRT_3
    stau_over_2 = s2tau * IV_HALF
    tau_j = cos_j.sqr() * T_IV
    t_j = sin_j.sqr() * T_IV
    z_j = s2tau * u_j

    erf_diff = (u_j + stau_over_2).erf() - (u_j - stau_over_2).erf()
    inv_ch = z_j.cosh().inv()
    inv_ch2 = inv_ch.sqr()

    sig_s2 = (
        IV_HALF * erf_diff * inv_ch2 * s2tau
        + TWO_OVER_SQRT_PI * (-(u_j.sqr() + IV_HALF * tau_j)).exp() * inv_ch
    )

    inv_2t = (IV2 * t_j).inv()
    e_m = (-(z_j - t_j).sqr() * inv_2t).exp()
    e_p = (-(z_j + t_j).sqr() * inv_2t).exp()
    pz = (IV_HALF * INV_SQRT_2PI / SQRT_T) * sin_j.inv() * (e_m + e_p)

    # K2(theta) = cos(theta) * I2(theta) removes 1/cos(theta) singularity completely.
    return sig_s2 * pz, (IV1 / SQRT_3) * sig_s2.sqr() * pz


def _eval_half2_r2(sin_j, cos_j, v_j, U_max, Z_k):
    """theta in [pi/4, pi/2 - eps], Region 2: z = z_split + (Z_k - z_split)*v.
    Drops strictly positive Term 2 (where u >= U_max = 4.5, < 2e-9), preserving lower bound."""
    s2tau = cos_j * SQRT_3
    tau_j = cos_j.sqr() * T_IV
    t_j = sin_j.sqr() * T_IV
    z_split = s2tau * U_max
    dz_dv = Z_k - z_split
    z_j = z_split + dz_dv * v_j

    inv_s2tau = s2tau.inv()
    erf_diff = ((z_j + tau_j) * inv_s2tau).erf() - ((z_j - tau_j) * inv_s2tau).erf()
    inv_ch2 = z_j.cosh().inv().sqr()
    sigma_lo = IV_HALF * erf_diff * inv_ch2

    inv_2t = (IV2 * t_j).inv()
    e_m = (-(z_j - t_j).sqr() * inv_2t).exp()
    e_p = (-(z_j + t_j).sqr() * inv_2t).exp()
    pz = (IV_HALF * INV_SQRT_2PI / SQRT_T) * sin_j.inv() * (e_m + e_p)

    return sigma_lo * pz * dz_dv, cos_j * sigma_lo.sqr() * pz * dz_dv


def certified_lower_bound():
    t0 = time.time()
    inv_24 = Iv(Fraction(1, 24))
    th_mid = Decimal("0.7853981633974483")  # inside (0, pi/2), near pi/4
    th_max = C_LO.subtract(C_LO.multiply(PI.lo, D_HALF), Decimal("0.0012"))

    # --- Half 1: [0, th_mid] ---
    n1 = 64
    nu1_mid = 110
    nu1_box = 28
    U1_max = Decimal("5.0")
    du1_m = U1_max / Decimal(nu1_mid)
    du1_b = U1_max / Decimal(nu1_box)

    h1_lo = D0
    h1_hi = D0
    for k in range(n1):
        a = th_mid * Decimal(k) / Decimal(n1)
        b = th_mid * Decimal(k + 1) / Decimal(n1)
        h = Iv(b) - Iv(a)
        m = (a + b) * D_HALF

        sm = Jet2(iv_sin(Iv(m)))
        cm = Jet2(iv_cos(Iv(m)))
        I1_m = IV0
        I2_m = IV0
        for j in range(nu1_mid):
            ua = du1_m * Decimal(j)
            ub = du1_m * Decimal(j + 1)
            hu = Iv(ub) - Iv(ua)
            um = (ua + ub) * D_HALF
            f1m, f2m = _eval_half1(sm, cm, Jet2(Iv(um), IV1, IV0))
            f1b, f2b = _eval_half1(sm, cm, Jet2(Iv(ua, ub), IV1, IV0))
            hu3 = hu * hu.sqr() * inv_24
            I1_m = I1_m + hu * f1m.v + hu3 * f1b.d2
            I2_m = I2_m + hu * f2m.v + hu3 * f2b.d2
        I1_m = IV2 * I1_m
        I2_m = IV2 * I2_m
        J_m = (IV2 * T_IV * sm.v * cm.v) * I1_m * I2_m.sqrt()

        th_b = Jet2(Iv(a, b), IV1, IV0)
        sb = th_b.sin()
        cb = th_b.cos()
        I1_b = Jet2(IV0)
        I2_b = Jet2(IV0)
        for j in range(nu1_box):
            ua = du1_b * Decimal(j)
            ub = du1_b * Decimal(j + 1)
            hu = Iv(ub) - Iv(ua)
            f1tb, f2tb = _eval_half1(sb, cb, Jet2(Iv(ua, ub)))
            I1_b = I1_b + f1tb * hu
            I2_b = I2_b + f2tb * hu
        I1_b = I1_b * IV2
        I2_b = I2_b * IV2
        # Mean-value intersection tightening of I1([a,b]), I2([a,b])
        half_h = Iv(-h.hi * D_HALF, h.hi * D_HALF)
        v1_mvt = I1_m + half_h * I1_b.d1
        v2_mvt = I2_m + half_h * I2_b.d1
        I1_b.v = Iv(max(I1_b.v.lo, v1_mvt.lo), min(I1_b.v.hi, v1_mvt.hi))
        I2_b.v = Iv(max(I2_b.v.lo, v2_mvt.lo), min(I2_b.v.hi, v2_mvt.hi))

        J_b = (sb * cb) * (IV2 * T_IV) * I1_b * I2_b.sqrt()
        contrib = h * J_m + h * h.sqr() * inv_24 * J_b.d2
        h1_lo = C_LO.add(h1_lo, contrib.lo)
        h1_hi = C_HI.add(h1_hi, contrib.hi)

    print(
        f"[LB] Half 1 done in {time.time() - t0:.2f}s: [{h1_lo}, {h1_hi}] (w={h1_hi - h1_lo:.2e})",
        file=sys.stderr,
    )

    # --- Half 2: [th_mid, th_max] ---
    t1 = time.time()
    U2_max = Iv(Decimal("4.5"))
    nu2_mid = 90
    nu2_box = 24
    nv2_mid = 36
    nv2_box = 14
    du2_m = Decimal("4.5") / Decimal(nu2_mid)
    du2_b = Decimal("4.5") / Decimal(nu2_box)
    dv2_m = D1 / Decimal(nv2_mid)
    dv2_b = D1 / Decimal(nv2_box)

    th_s2 = Decimal("1.48")
    n2a = 48
    n2b = 40
    th2s = [th_mid + (th_s2 - th_mid) * Decimal(i) / Decimal(n2a) for i in range(n2a)]
    th2s += [th_s2 + (th_max - th_s2) * Decimal(i) / Decimal(n2b) for i in range(n2b + 1)]

    h2_lo = D0
    h2_hi = D0
    for k in range(len(th2s) - 1):
        a = th2s[k]
        b = th2s[k + 1]
        h = Iv(b) - Iv(a)
        m = (a + b) * D_HALF

        z_split_a_f = 4.5 * math.sqrt(3.0) * math.cos(float(a))
        t_b_f = 1.5 * math.sin(float(b)) ** 2
        zmax_f = max(z_split_a_f + 0.5, t_b_f + 6.5 * math.sqrt(t_b_f))
        Z_k = Iv(Decimal(f"{zmax_f:.4f}"))
        # Drop Region 2 when tau <= 0.03 (exact lower bound losing < 1e-8)
        use_r2 = (1.5 * math.cos(float(b)) ** 2 > 0.03) and (z_split_a_f < zmax_f - 0.1)

        sm = Jet2(iv_sin(Iv(m)))
        cm = Jet2(iv_cos(Iv(m)))
        I1_m = IV0
        K2_m = IV0
        for j in range(nu2_mid):
            ua = du2_m * Decimal(j)
            ub = du2_m * Decimal(j + 1)
            hu = Iv(ub) - Iv(ua)
            um = (ua + ub) * D_HALF
            f1m, fk2m = _eval_half2_r1(sm, cm, Jet2(Iv(um), IV1, IV0))
            f1b, fk2b = _eval_half2_r1(sm, cm, Jet2(Iv(ua, ub), IV1, IV0))
            hu3 = hu * hu.sqr() * inv_24
            I1_m = I1_m + hu * f1m.v + hu3 * f1b.d2
            K2_m = K2_m + hu * fk2m.v + hu3 * fk2b.d2
        if use_r2:
            for j in range(nv2_mid):
                va = dv2_m * Decimal(j)
                vb = dv2_m * Decimal(j + 1)
                hv = Iv(vb) - Iv(va)
                vm = (va + vb) * D_HALF
                f1m, fk2m = _eval_half2_r2(sm, cm, Jet2(Iv(vm), IV1, IV0), U2_max, Z_k)
                f1b, fk2b = _eval_half2_r2(sm, cm, Jet2(Iv(va, vb), IV1, IV0), U2_max, Z_k)
                hv3 = hv * hv.sqr() * inv_24
                I1_m = I1_m + hv * f1m.v + hv3 * f1b.d2
                K2_m = K2_m + hv * fk2m.v + hv3 * fk2b.d2
        I1_m = IV2 * I1_m
        K2_m = IV2 * K2_m
        J_m = (IV2 * T_IV * sm.v * cm.v.sqrt()) * I1_m * K2_m.sqrt()

        th_b = Jet2(Iv(a, b), IV1, IV0)
        sb = th_b.sin()
        cb = th_b.cos()
        I1_b = Jet2(IV0)
        K2_b = Jet2(IV0)
        for j in range(nu2_box):
            ua = du2_b * Decimal(j)
            ub = du2_b * Decimal(j + 1)
            hu = Iv(ub) - Iv(ua)
            f1tb, fk2tb = _eval_half2_r1(sb, cb, Jet2(Iv(ua, ub)))
            I1_b = I1_b + f1tb * hu
            K2_b = K2_b + fk2tb * hu
        if use_r2:
            for j in range(nv2_box):
                va = dv2_b * Decimal(j)
                vb = dv2_b * Decimal(j + 1)
                hv = Iv(vb) - Iv(va)
                f1tb, fk2tb = _eval_half2_r2(sb, cb, Jet2(Iv(va, vb)), U2_max, Z_k)
                I1_b = I1_b + f1tb * hv
                K2_b = K2_b + fk2tb * hv
        I1_b = I1_b * IV2
        K2_b = K2_b * IV2
        half_h = Iv(-h.hi * D_HALF, h.hi * D_HALF)
        v1_mvt = I1_m + half_h * I1_b.d1
        v2_mvt = K2_m + half_h * K2_b.d1
        I1_b.v = Iv(max(I1_b.v.lo, v1_mvt.lo), min(I1_b.v.hi, v1_mvt.hi))
        K2_b.v = Iv(max(K2_b.v.lo, v2_mvt.lo), min(K2_b.v.hi, v2_mvt.hi))

        J_b = (sb * cb.sqrt()) * (IV2 * T_IV) * I1_b * K2_b.sqrt()
        contrib = h * J_m + h * h.sqr() * inv_24 * J_b.d2
        h2_lo = C_LO.add(h2_lo, contrib.lo)
        h2_hi = C_HI.add(h2_hi, contrib.hi)

    print(
        f"[LB] Half 2 done in {time.time() - t1:.2f}s: [{h2_lo}, {h2_hi}] (w={h2_hi - h2_lo:.2e})",
        file=sys.stderr,
    )
    tot_lo = C_LO.add(h1_lo, h2_lo)
    tot_hi = C_HI.add(h1_hi, h2_hi)
    print(
        f"[LB] TOTAL certified lower bound: >= {tot_lo} (box hi {tot_hi}) in {time.time() - t0:.2f}s",
        file=sys.stderr,
    )
    return tot_lo


# ---------------------------------------------------------------------------
# 4. Part 2: Certified Upper Bound via 6-RSB T=0 Convex-Chord Cole-Hopf
# ---------------------------------------------------------------------------
def certified_upper_bound():
    t0 = time.time()
    qs = [
        Fraction(0),
        Fraction(1028, 10000),
        Fraction(333, 1000),
        Fraction(5344, 10000),
        Fraction(7432, 10000),
        Fraction(8969, 10000),
        Fraction(9753, 10000),
        Fraction(1),
    ]
    cs = [
        Fraction(0),
        Fraction(2841, 10000),
        Fraction(5549, 10000),
        Fraction(8763, 10000),
        Fraction(14332, 10000),
        Fraction(25891, 10000),
        Fraction(6609, 1000),
    ]
    k = len(cs) - 1  # 6

    # Non-uniform x-grid on [0, 7.5], fine near x = 0 where curvature is largest:
    # [0, 1.0] step 0.02 (50 pts), [1.0, 2.6] step 0.04 (40 pts),
    # [2.6, 4.6] step 0.1 (20 pts), [4.6, 7.6] step 0.25 (12 pts) -> 123 pts
    xs_frac = [Fraction(i, 50) for i in range(50)]
    xs_frac += [Fraction(1) + Fraction(i, 25) for i in range(40)]
    xs_frac += [Fraction(13, 5) + Fraction(i, 10) for i in range(20)]
    xs_frac += [Fraction(23, 5) + Fraction(i, 4) for i in range(13)]
    xs = [Iv(xf) for xf in xs_frac]
    M = len(xs) - 1

    # Step 6 (q_6 -> 1): exact closed form for Phi_gamma(q_6, x)
    dt = Iv(qs[k + 1] - qs[k])
    s = dt.sqrt()
    inv_s = IV1 / s
    c = Iv(cs[k])
    cs_prod = c * s
    u_hi = []
    for x in xs:
        p1 = iv_Phi(x * inv_s + cs_prod)
        p2 = iv_Phi((-x) * inv_s + cs_prod)
        val = IV_HALF * c * dt + x + iv_ln(p1 + iv_exp((-IV2) * c * x) * p2) / c
        u_hi.append(val.hi)

    def cell_int_exp_hi(A, B, a_iv, sl_iv, x_iv, c_iv, dt_iv, inv_s_iv, shift_dec):
        mu = x_iv + c_iv * sl_iv * dt_iv
        pB = IV1 if B is None else iv_Phi((B - mu) * inv_s_iv)
        pA = IV0 if A is None else iv_Phi((A - mu) * inv_s_iv)
        diff = pB - pA
        if diff.hi <= D0:
            return D0
        d_hi = min(D1, diff.hi)
        ex = (
            c_iv * a_iv
            + c_iv * sl_iv * x_iv
            + IV_HALF * (c_iv * sl_iv).sqr() * dt_iv
            - Iv(shift_dec)
        )
        return C_HI.multiply(iv_exp(ex).hi, d_hi)

    y_fracs = [-xf for xf in reversed(xs_frac[1:])] + xs_frac
    y_ivs = [Iv(yf) for yf in y_fracs]
    N_full = len(y_fracs) - 1

    for i in range(k - 1, 0, -1):
        dt = Iv(qs[i + 1] - qs[i])
        s = dt.sqrt()
        inv_s = IV1 / s
        c = Iv(cs[i])
        s_f = math.sqrt(float(qs[i + 1] - qs[i]))
        c_f = float(cs[i])
        rad = 6.2 * s_f + c_f * float(qs[i + 1] - qs[i]) + 0.1

        u_full = list(reversed(u_hi[1:])) + u_hi
        segs = []
        for j in range(N_full):
            y0f, y1f = y_fracs[j], y_fracs[j + 1]
            u0f, u1f = Fraction(u_full[j]), Fraction(u_full[j + 1])
            slf = (u1f - u0f) / (y1f - y0f)
            af = u0f - slf * y0f
            segs.append((y_ivs[j], y_ivs[j + 1], Iv(af), Iv(slf)))

        new_u_hi = []
        for r, x in enumerate(xs):
            xf = float(xs_frac[r])
            shift = C_LO.multiply(c.lo, u_hi[r])
            j_lo = 0
            while j_lo < N_full and float(y_fracs[j_lo + 1]) < xf - rad:
                j_lo += 1
            j_hi = N_full
            while j_hi > j_lo and float(y_fracs[j_hi - 1]) > xf + rad:
                j_hi -= 1

            total_hi = D0
            # Left tail (-inf, y_{j_lo}]: valid upper bound by 1-Lipschitzness of Phi_gamma
            a_left = Fraction(u_full[j_lo]) + y_fracs[j_lo]
            total_hi = C_HI.add(
                total_hi, cell_int_exp_hi(None, y_ivs[j_lo], Iv(a_left), -IV1, x, c, dt, inv_s, shift)
            )
            # Interior chords
            for j in range(j_lo, j_hi):
                A, B, a_iv, sl_iv = segs[j]
                total_hi = C_HI.add(
                    total_hi, cell_int_exp_hi(A, B, a_iv, sl_iv, x, c, dt, inv_s, shift)
                )
            # Right tail [y_{j_hi}, +inf): valid upper bound by 1-Lipschitzness
            a_right = Fraction(u_full[j_hi]) - y_fracs[j_hi]
            total_hi = C_HI.add(
                total_hi, cell_int_exp_hi(y_ivs[j_hi], None, Iv(a_right), IV1, x, c, dt, inv_s, shift)
            )

            val = (Iv(shift) + iv_ln(Iv(total_hi))) / c
            new_u_hi.append(val.hi)
        u_hi = new_u_hi
        print(f"[UB] step i={i} done in {time.time() - t0:.2f}s", file=sys.stderr)

    # Final step i = 0 (c_0 = 0 on [0, q_1], evaluated at x = 0 only)
    dt = Iv(qs[1] - qs[0])
    s = dt.sqrt()
    inv_s = IV1 / s
    phi0 = IV0
    for j in range(M):
        x0f, x1f = xs_frac[j], xs_frac[j + 1]
        u0f, u1f = Fraction(u_hi[j]), Fraction(u_hi[j + 1])
        slf = (u1f - u0f) / (x1f - x0f)
        af = u0f - slf * x0f
        za = xs[j] * inv_s
        zb = xs[j + 1] * inv_s
        p_diff = iv_Phi(zb) - iv_Phi(za)
        g_diff = INV_SQRT_2PI * (iv_exp(-IV_HALF * za.sqr()) - iv_exp(-IV_HALF * zb.sqr()))
        phi0 = phi0 + Iv(af) * p_diff + Iv(slf) * s * g_diff
    af_tail = Fraction(u_hi[M]) - xs_frac[M]
    zm = xs[M] * inv_s
    phi0 = phi0 + Iv(af_tail) * (IV1 - iv_Phi(zm)) + s * INV_SQRT_2PI * iv_exp(-IV_HALF * zm.sqr())
    phi0 = IV2 * phi0

    pen = Fraction(1, 4) * sum(cs[j] * (qs[j + 1] ** 2 - qs[j] ** 2) for j in range(k + 1))
    ub_iv = phi0 - Iv(pen)
    print(
        f"[UB] TOTAL certified upper bound: <= {ub_iv.hi} in {time.time() - t0:.2f}s",
        file=sys.stderr,
    )
    return ub_iv.hi


def self_test():
    assert Decimal("3.141592653589793") < PI.lo < PI.hi < Decimal("3.141592653589794")
    e2 = iv_exp(iv_ln(IV2))
    assert e2.lo <= D2 <= e2.hi
    s1, c1 = iv_sin(Iv(Decimal("0.7"))), iv_cos(Iv(Decimal("0.7")))
    sc = s1.sqr() + c1.sqr()
    assert sc.lo <= D1 <= sc.hi
    for xv in [Decimal("0.5"), Decimal("3.19"), Decimal("3.21"), Decimal("6.0")]:
        ef = iv_erf(xv) + iv_erfc(xv)
        assert ef.lo <= D1 <= ef.hi


def main():
    t_start = time.time()
    self_test()
    lb = certified_lower_bound()
    ub = certified_upper_bound()
    assert lb < ub, f"Invalid enclosure: {lb} >= {ub}"
    # Round outward to clean 9-decimal-place exact rational strings
    q_fmt = Decimal("0.000000001")
    lo_out = lb.quantize(q_fmt, rounding=ROUND_FLOOR)
    hi_out = ub.quantize(q_fmt, rounding=ROUND_CEILING)
    assert Fraction(lo_out) <= Fraction(lb) < Fraction(ub) <= Fraction(hi_out)
    print(
        f"[DONE] P_* in [{lo_out}, {hi_out}], width = {hi_out - lo_out} in {time.time() - t_start:.2f}s",
        file=sys.stderr,
    )
    print(json.dumps({"interval": [str(lo_out), str(hi_out)]}))


if __name__ == "__main__":
    main()
