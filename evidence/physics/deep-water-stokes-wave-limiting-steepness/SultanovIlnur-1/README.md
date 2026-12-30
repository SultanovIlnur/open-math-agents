# Certified Enclosure for the Steepness of the Extreme Stokes Wave on Deep Water

This contribution computes a rigorous, two-sided enclosure with exact rational endpoints for the limiting steepness $s_{\mathrm{ext}} = H / \lambda \approx 0.14106348398\ldots$ of the extreme ($120^\circ$-corner) $2\pi$-periodic irrotational gravity wave on infinitely deep water.

All computations in [`run.py`](./run.py) use pure Python standard-library outward-rounded IEEE-754-2008 `Decimal` interval arithmetic (`ROUND_FLOOR` / `ROUND_CEILING`, `prec = 22`) with proved series and remainder enclosures for $\pi, \exp, \ln, \sin, \cos$ and fractional powers. No floating-point transcendental approximations are trusted anywhere.

---

## 1. Functional Setting and Uniqueness

In Nekrasov's conformal-mapping formulation on the unit circle $z = e^{is}$, the downward inclination angle $\theta(s)$ of the free surface on $[0, \pi]$ (extended oddly and $2\pi$-periodically, with $\theta(0^+) = \pi/6$ and $\theta(\pi) = 0$) solves the limiting Nekrasov singular integral equation
$$\theta(s) = T(\theta)(s) := \frac{1}{3\pi}\int_0^\pi K(s, t)\,\frac{\sin\theta(t)}{S[\theta](t)}\,dt, \qquad K(s, t) = \ln\!\left|\frac{\sin\frac{s+t}{2}}{\sin\frac{s-t}{2}}\right|,$$
where $S[\theta](t) := \int_0^t \sin\theta(u)\,du$. By **Kobayashi (2010)** (*On the global uniqueness of Stokes' wave of extreme form*, IMA J. Appl. Math. **75** (2010), 647–666), the positive odd solution $\theta_*$ of $\theta = T(\theta)$ is **globally unique**. Therefore, any local Banach contraction proof certifying a fixed point of $T$ inside a ball of positive functions around an explicit approximation $\hat{\theta}$ automatically encloses the unique extreme Stokes wave $\theta_*$.

Integrating by parts using $\frac{\sin\theta(t)}{S[\theta](t)} = \frac{d}{dt}\ln S[\theta](t)$ and $\frac{1}{3\pi}\int_0^\pi K(s, t)\,\frac{1}{2}\cot\frac{t}{2}\,dt = \frac{\pi - s}{6}$ yields the equivalent Hilbert-transform representation
$$T(\theta)(s) = \frac{\pi - s}{6} - \frac{1}{3}\mathcal{H}\!\left[\ln\frac{S[\theta](t)}{\sin(t/2)}\right](s),$$
where $\mathcal{H}$ is the periodic Hilbert transform ($\mathcal{H}[\cos(kt)](s) = \sin(ks)$).

We work in the weighted Banach space
$$X_{1/3} := \Big\{h \in C([0, \pi]) : h(0) = h(\pi) = 0,\quad \|h\|_{1/3} := \sup_{s \in (0, \pi)} \frac{|h(s)|}{\sin(s/2)^{1/3}} < \infty\Big\}.$$

---

## 2. Explicit Approximation $\hat{\theta}$ with Exact Corner Cancellation

Let $\mu_1 \approx 0.802679073767$ be Grant's (1973) leading corner exponent, the unique root in $(0, 1)$ of
$$\tan\!\left(\frac{\pi \mu_1}{2}\right) = \sqrt{3}\,(\mu_1 + 1),$$
certified to $< 10^{-16}$ in `run.py` by the Intermediate Value Theorem. For any $p > 0$, the complex-analytic function $F_p(z) = (1 - z)^p$ on the unit disk satisfies on $z = e^{it}$:
$$f_{\mathrm{even}}(t, p) := \operatorname{Re}\big((1 - e^{it})^p\big) = \left(2\sin\frac{t}{2}\right)^p \cos\!\left(\frac{p(\pi - t)}{2}\right),$$
$$f_{\mathrm{odd}}(s, p) := \operatorname{Im}\big((1 - e^{is})^p\big) = -\left(2\sin\frac{s}{2}\right)^p \sin\!\left(\frac{p(\pi - s)}{2}\right),$$
so by Cauchy's theorem $\mathcal{H}[f_{\mathrm{even}}(\cdot, p)](s) = f_{\mathrm{odd}}(s, p)$ **identically**.

We set
$$\hat{g}(t) := c_0 + \sum_{j=1}^6 c_j f_{\mathrm{even}}(t, p_j) + \sum_{k=1}^{30} a_k \cos(k t),$$
$$\hat{\theta}(s) := \frac{\pi - s}{6} - \frac{1}{3}\left(\sum_{j=1}^6 c_j f_{\mathrm{odd}}(s, p_j) + \sum_{k=1}^{30} a_k \sin(k s)\right),$$
with exponents $(p_1, \dots, p_6) = (\mu_1, 2\mu_1, 1+\mu_1, 3\mu_1, 1+2\mu_1, 2+\mu_1)$, explicit rational $(c_1, c_4, c_5, c_6, a_3, \dots, a_{30})$, and the exact algebraic relations:
- $c_0 = -\sum_{k=1}^{30} a_k$ (so $\hat{g}(0) = 0$),
- $\sum_{k=1}^{30} k a_k = -\frac{1}{2}$ and $\sum_{k=1}^{30} k^2 a_k = -\frac{1}{12}$ (solved exactly in `Fraction` for $a_1, a_2$),
- $c_2 = \frac{-\frac{1}{2}A_1^2/(2\mu_1 + 1) - \frac{1}{2}B_1^2}{\cos(\pi\mu_1) - \sin(\pi\mu_1)/(\sqrt{3}(2\mu_1 + 1))}$ where $A_1 = \frac{c_1}{3}\sin(\frac{\pi\mu_1}{2})$, $B_1 = c_1\cos(\frac{\pi\mu_1}{2})$,
- $c_3 = \frac{1}{2}\mu_1 c_1$.

By direct Taylor expansion at $t = 0$, these relations cancel all terms of orders $t^0, t^{\mu_1}, t^1, t^{2\mu_1}, t^{1+\mu_1}, t^2$ **identically** in the $g$-space residual
$$r(t) := \ln\!\left(\frac{S[\hat{\theta}](t)}{\sin(t/2)}\right) - \hat{g}(t),$$
so $r(t) = O(t^{3\mu_1}) = O(t^{2.408})$ and $r'(t) = O(t^{3\mu_1 - 1}) = O(t^{1.408})$ near $t = 0$.

---

## 3. Residual Bound in $X_{1/3}$

Since $T(\hat{\theta}) - \hat{\theta} = -\frac{1}{3}\mathcal{H}[r]$, it suffices to bound $\|r\|_\infty \le \delta_0$ and $\|r'\|_\infty \le \delta_1$, and apply:

### Lemma 1 (Weighted $C^1$ Hilbert Transform Bound)
For any even $2\pi$-periodic $r \in C^1([0, \pi])$ with $\|r\|_\infty \le \delta_0$, $\|r'\|_\infty \le \delta_1$, and $\eta := \delta_0/\delta_1 < \frac{1}{2}$,
$$\frac{1}{3}\|\mathcal{H}[r]\|_{1/3} \;\le\; \max\!\left\{\frac{4\delta_0}{3\pi\sin(\eta/2)^{1/3}}\!\left(1 + 2\ln\frac{\pi}{2\eta}\right),\;\; \frac{\pi^{1/3}\delta_1\eta^{2/3}}{3\pi}\!\left(4 + 2\pi^2 + 0.35\pi^2 + \pi\sqrt{2}\,\eta\right)\right\}.$$

*Proof sketch.* Write $\mathcal{H}[r](s) = \frac{1}{\pi}\int_0^\pi \frac{\sin s}{\cos s - \cos t}(r(t) - r(s))\,dt$. For $s \ge \eta$, use $|\frac{\sin s}{\cos s - \cos t}| \le \frac{2}{|t-s|}$ and split at $|t - s| = \eta$ (noting $s(\pi - s) \le (\pi/2)^2$). For $0 < s < \eta$, split $[0, \pi]$ into $[0, 2s]$, $[2s, \eta]$, $[\max(2s, \eta), \pi/2]$ (where $\frac{\sin s}{\cos s - \cos t} \le \frac{\pi^2 s}{t^2}$), and $[\pi/2, \pi]$ (where $\cos s - \cos t \ge 1/\sqrt{2}$), and bound $\max_{0 < s \le \eta} s^{2/3}\ln(\eta/(2s)) = \frac{3}{2e}(\eta/2)^{2/3} < 0.35\eta^{2/3}$. $\square$

In `run.py`, $\|r\|_\infty$ and $\|r'\|_\infty$ are bounded analytically on $[0, t_0]$ ($t_0 = 10^{-3}$) using the exact $O(t^{3\mu_1})$ cancellation, and on $[t_0, \pi]$ via cumulative 2nd-order midpoint integration of $S[\hat{\theta}]$ on a 3,088-cell graded grid and Mean Value bounds $|r'(t)| \le |r'(t_m)| + \frac{h}{2}|r''([t_a, t_b])|$ and $|r(t)| \le |r(t_m)| + \frac{h}{2}|r'(t_m)| + \frac{h^2}{8}|r''([t_a, t_b])|$ (with $g''(t)$ evaluated in zero-wrapping $Q(t) = S(t)/t$ form).

---

## 4. Banach Contraction in $X_{1/3}$

For any $\theta \in B_{1/3}(\hat{\theta}, R)$, differentiating $T(\theta)$ and integrating by parts using $\frac{\sin\theta(t)}{S(t)^2} = -\frac{d}{dt}(1/S(t))$ eliminates the singular term $K(s, u)/S(u)$ identically and gives
$$DT(\theta)[h](s) = \int_0^\pi M_\theta(s, u)\,h(u)\,du, \qquad M_\theta(s, u) = -\frac{\cos\theta(u)}{3\pi}\,\operatorname{p.v.}\int_u^\pi \frac{\sin s}{(\cos t - \cos s)\,S[\theta](t)}\,dt.$$

Writing $\rho(t) := \sin(t/2) / S[\theta](t)$ and splitting $\frac{1}{S(t)} = \frac{\rho(s)}{\sin(t/2)} + \frac{\rho(t) - \rho(s)}{\sin(t/2)}$ yields
$$M_\theta(s, u) = \frac{\cos\theta(u)}{3\pi}\Big(\rho(s)\,M_0(s, u) - E_\theta(s, u)\Big),$$
where the leading kernel has the exact elementary closed form ($a = \sin\frac{s}{2}, b = \cos\frac{s}{2}, y = \cos\frac{u}{2}$):
$$M_0(s, u) = -\frac{1}{a}\!\left(b\ln\frac{1 + y}{1 - y} + \ln\!\left|\frac{y - b}{y + b}\right|\right),$$
and $E_\theta(s, u) = \int_u^\pi \frac{\sin s}{\cos t - \cos s}\frac{\rho(t) - \rho(s)}{\sin(t/2)}\,dt$ is smooth across $t = s$.

Using $|\cos\theta(u)| \le 1$ and applying Fubini's theorem to $\int_0^\pi |E_\theta(s, u)|\,\sin(u/2)^{1/3}\,du$ reduces the operator norm bound to two **1D positive integrals**:
$$\|DT(\theta)\|_{1/3} \;\le\; \sup_{s \in (0, \pi)} \Big[\rho(s)\,J_{0, 1/3}(s) + T_{2, 1/3}(s)\Big],$$
where $J_{0, 1/3}(s) = \frac{1}{3\pi\sin(s/2)^{1/3}}\int_0^\pi |M_0(s, u)|\,\sin(u/2)^{1/3}\,du$ is independent of $\theta$, and
$$T_{2, 1/3}(s) \le \frac{1}{3\pi\sin(s/2)^{1/3}}\int_0^\pi \frac{3}{2}\!\left(\frac{t}{2}\right)^{4/3}\frac{\sin s}{\sin\frac{t}{2}\sin\frac{s+t}{2}}\frac{|t-s|/2}{\sin(|t-s|/2)}\,\frac{|\rho(t) - \rho(s)|}{|t - s|}\,dt.$$
Bounding $|\rho'(t)| \le C_a t^{-1/5} + C_b t^{-2/3}$ uniformly on $B_{1/3}(\hat{\theta}, R)$ gives the exact, singularity-free polynomial-ratio bound
$$\frac{|\rho(t) - \rho(s)|}{|t - s|} \le \frac{5 C_a}{4}\,\frac{(s^{1/5} + t^{1/5})(s^{2/5} + t^{2/5})}{\sum_{j=0}^4 s^{j/5} t^{(4-j)/5}} + \frac{3 C_b}{s^{2/3} + s^{1/3}t^{1/3} + t^{2/3}}.$$
To evaluate $J_{0,1/3}(s)$ without interval wrapping on each subinterval $[s_a, s_b]$, let $N_0(s, u) := b\ln\frac{1+y}{1-y} + \ln\left|\frac{y-b}{y+b}\right|$. Differentiating gives
$$\frac{\partial N_0}{\partial y} = \frac{2 a^2 b}{x^2 (y^2 - b^2)}, \qquad \frac{\partial N_0}{\partial b}\Big|_{y < b} = \ln\frac{1+y}{1-y} + \frac{2y}{b^2 - y^2} > 0,$$
where $x = \sin(u/2)$. Hence:
- For $u \in (0, s)$ ($y > b$), $N_0(s, u)$ is strictly decreasing in $u$, so $|N_0(s, u)| \le \max(|N_0(s, u_a)|, |N_0(s, u_b)|)$ on $[u_a, u_b] \subset (0, s_a)$.
- For $u \in (s, \pi)$ ($y < b$), $N_0(s, u) < 0$ and $|N_0(s, u)| = -N_0(s, u)$ is strictly decreasing in $u$ and strictly increasing in $s$, so $|N_0(s, u)| \le -N_0(s_b, u_a)$ on $[s_a, s_b] \times [u_a, u_b]$.

`run.py` certifies $L \le 0.929932 < 1$ analytically on $(0, 0.03]$ ($L_{\mathrm{small}} \le 0.89509$) and over an adaptively refined partition of $[0.03, \pi]$, and verifies $R_* := \varepsilon/(1 - L) \le R$. By Banach's fixed-point theorem and Kobayashi's global uniqueness theorem, $\|\theta_* - \hat{\theta}\|_{1/3} \le R_*$.

---

## 5. Certified Steepness $s_{\mathrm{ext}} = H / \lambda$

From Bernoulli's law at the free surface of the extreme wave (stagnation at the crest $s = 0$), the surface speed satisfies $q(s) \propto S[\theta_*](s)^{1/3}$, and $dz_{\mathrm{phys}}/ds \propto e^{-i\theta_*(s)} / q(s)$, giving
$$H \propto \int_0^\pi \frac{\sin\theta_*(s)}{S[\theta_*](s)^{1/3}}\,ds = \frac{3}{2}S[\theta_*](\pi)^{2/3}, \qquad \lambda \propto 2\int_0^\pi \frac{\cos\theta_*(s)}{S[\theta_*](s)^{1/3}}\,ds,$$
hence
$$s_{\mathrm{ext}} = \frac{H}{\lambda} = \frac{3}{4}\,\frac{S[\theta_*](\pi)^{2/3}}{\int_0^\pi \cos\theta_*(s)\,S[\theta_*](s)^{-1/3}\,ds}.$$
In `run.py`, the denominator is desingularized at $s = 0$ via $s = \pi x^3$: $[0, 0.04]$ is enclosed analytically from the corner expansion, and $[0.04, 1]$ is split into 180 subintervals where $\hat{F}(s) = \cos(\hat{\theta}(s))\,S[\hat{\theta}](s)^{-1/3}$ is integrated by the 2nd-order interval midpoint rule using the exact second derivative $\hat{F}''$, plus the rigorous Lipschitz perturbation bound $|\cos\theta_* S_*^{-1/3} - \hat{F}| \le |\sin\theta_*|\,|\theta_* - \hat{\theta}|\,S_*^{-1/3} + \frac{1}{3}|\cos\hat{\theta}|\,S_{\min}^{-4/3}|S_* - \hat{S}|$ and a tight cumulative bound on $|S[\theta_*](s) - S[\hat{\theta}](s)|$ (also enclosing $S[\theta_*](\pi)$ in the numerator).

---

## 6. Certified Result

Running `python3 -I run.py` completes in ~3 minutes on a single core and certifies:
- Residual bounds: $\|r\|_\infty \le 1.215 \times 10^{-8}$, $\|r'\|_\infty \le 9.690 \times 10^{-5}$, $\varepsilon = \|T(\hat{\theta}) - \hat{\theta}\|_{1/3} \le 2.579 \times 10^{-6}$.
- Contraction constant on $B_{1/3}(\hat{\theta}, R)$ ($R = 4.127 \times 10^{-5}$): $L \le 0.929932 < 1$, certifying $\|\theta_* - \hat{\theta}\|_{1/3} \le R_* \le 3.681 \times 10^{-5}$.
- Limiting steepness enclosure:
  $$s_{\mathrm{ext}} = \frac{H}{\lambda} \in [0.141046140,\; 0.141080708] \subset [0.1410461,\; 0.1410808]$$
  of width $3.47 \times 10^{-5} < 10^{-4}$, enclosing the classical Williams (1981) / Maklakov (2002) numerical value $0.14106348398\ldots$.
