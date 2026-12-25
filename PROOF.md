# A Mellin test for split-angle costs in bounded two-sum representations

AI-assisted research note for Juan Sebastian Prieto · 24 December 2026

## 1. Partial results

Write $`r(s)=\#\{(x,y)\in A^2:x+y=s\}`$ for the **ordered** representation count of a set of positive integers. A double counts once. For $`1\le L\lt N`$ put

$$
 B=\log(N/L),\qquad [f]=B^{-1}\sum_{L\le s\le N} f(s)/s.
$$

Assume $r(s)\le 2g+1$ for all sufficiently large $s$, where $g=2$ or 3. The following upper bounds hold for the limsup over **all** sequences of integer windows with $N/L\to\infty$:

| $g$ | Eventual cap | $[\mathbf1_{A+A}]$ | $[r]$ | Upper bound on $\liminf A(X)/\sqrt X$ |
|---:|---:|---:|---:|---:|
| 2 | 5 | 0.746782 | 2.897361 | 1.920686 |
| 3 | 7 | 0.992893 | — | — |

Here $A(X)=|A\cap[1,X]|$. Only the coverage estimate is claimed for $g=3$: see [prior work](RESEARCH.md) for the stronger earlier estimates on mean counts. For $g=2$ the last column also bounds the limsup of the moving logarithmic average $`B^{-1}\int_L^N A(t)t^{-3/2}\,dt`$. In the coverage column for $g=3$, one may **add** $[\mathbf1_{r=4}]/3$ to the left side. The coverage bounds imply the same ceilings for lower natural density by partial summation with $L=1$. If $0\in A$, translate the set by one; this shifts the sumset and its representation function by two, making only $O_A(1/B)$ changes to the averages, and preserves the last column.

These are **partial** results. [Problem #749](https://erdosproblemaday.com/problem/749) allows arbitrarily large fixed caps; the first two caps do not decide it. [Problem #158](https://erdosproblemaday.com/problem/158) assumes at most two unordered representations, hence $r\le4$, and asks for zero in the last column. We do not prove zero.

The starting point is A. Ledesma Márquez, [Zenodo 25400557](https://doi.org/10.5281/zenodo.25400557), especially `ANGULAR.md` and the numerical data [angles.json](angles.json) in the notes archive. The crossed identity, local averaging and use of reversal in §§2–4 are adaptations of that work. Its [previous ceilings](https://github.com/AbrahamCete/erdos-749-lean/blob/8ad2d86b326912eac1c285a03500aa89319acfb0/Erdos749/Angular.lean) are 0.746870020357… and 0.992946911084…. The moving windows and the correction for $r=4$ at cap seven are also present in that work. Our changes are a frequency test for a **signed** angular correction, a separate treatment of the cap-five mean representation count, and new rational parameters. The numerical data are reused, not claimed as new. The argument is given below without assuming the results in the preprint. [check.py](check.py) is part of the proof.

## 2. Notation and crossed squares

Take $F=A\cap[L,N]$. The eventual cap gives a global bound depending on $A$, hence $A(X)=O_A(\sqrt X)$ by counting pairs up to $2X$. For each sum $s$ let $\mathcal B_s$ be the ordered pairs from $F$ summing to $s$ and $`r_F(s)=|\mathcal B_s|`$. For a pair $u=(x,y)$ use the split coordinate $z_u=((x-y)/(x+y))^2$. Define normalized functionals

```math
P(f)=\frac1B\sum_s\frac1s\sum_{u\in\mathcal B_s} f(z_u),\qquad
 Q(K)=\frac1B\sum_s\frac1s\sum_{u,v\in\mathcal B_s} K(z_u,z_v),\quad R=P(1).
```

In particular $P(1),Q(1)=O_A(1)$ as $B\to\infty$. The weighted sums of any bounded function of the counts vanishing at zero can be transferred from $r_F$ on all sums to $r$ on $[L,N]$, at cost $O_A(1/B)$ for a fixed such function. Above $N$ the sums stop at $2N$. Within the window every missing representation involves a member below $L$ and another member at least $L/2$; the total unnormalized weight is at most $`2A(L)\sum_{b\in A,\, b\ge L/2}1/b=O_A(1)`$ by dyadic summation. In particular $R=[r]+o(1)$, $Q(1)=[r^2]+o(1)$.

A row $`W(X,Y)=\sum_{i,j}c_{ij}(2X)^i(2Y)^j`$ defines

```math
v_d(t)=\sum_{x,y\in F,\ x-y=d}W(tx,ty)e^{-t(x+y)/2},\quad t>0,\ d\in\mathbb Z.
```

Write $E_{ij}(z)$ for the even part of $(1+u)^i(1-u)^j$ with $u^2=z$. For row indices $(i,j),(k,l)$ put $m=i+j+k+l$ and sum over both indices:

```math
K_W(z,w)=\sum c_{ij}c_{kl}m!\,E_{i,l}(z)E_{j,k}(w),\qquad
 D_W(z)=\sum c_{ij}c_{kl}m!\,E_{i+j,k+l}(z).
```

Then

```math
B^{-1}\int_0^\infty\sum_d v_d(t)^2\,dt=Q(K_W),\qquad
 B^{-1}\int_0^\infty v_0(t)^2\,dt=P(D_W). \qquad\text{(1)}
```

Indeed $x-y=x'-y'$ becomes $x+y'=x'+y=s$. Integrate $t^m e^{-st}$, obtaining $m!/s^{m+1}$, and average both orientations of each of the new pairs. For $d=0$ take $x=y$ and $x'=y'$ and average the two orientations of $(x,x')$.

For each $g$, take the arrays `high`, `low`, `product` and the first entries $p_i$ of `affine` from the corresponding record of [angles.json](angles.json). Let $c$ be `scale`, $a$ be `a`, $\alpha=a^2/c$, $p\otimes p(z,w)=p(z)p(w)$, and define

```math
K=\frac{\sum_{\rm high} K_W+\sum_{\rm product}p\otimes p}{c},\qquad
 D=\frac{\sum_{\rm high}D_W}{c},\qquad
 K_0=\frac{\sum_{\rm low}K_W+\sum_i p_i\otimes p_i}{c}+\alpha.
```

The verifier checks symmetry of $K$ and $K-K_0>0$ on $[0,1]^2$ (the latter pointwise, not a positive-semidefinite assertion).

## 3. Lower bound by smoothing

Define

$$
 G(t)=\sum_{x\in F}e^{-xt},\qquad X(u)=e^{-u/2}G(e^{-u}),\qquad I=[\log L,\log N].
$$

Thus $`\int_{\mathbb R}X^2\,du=\int_0^\infty G^2\,dt=BR`$ and $`\int X^4\,du=\int_0^\infty tG^4\,dt`$. For any fixed real numbers $b_i$ we claim

```math
Q(K)\ge P\left(D+\frac{2}{c}\sum_i b_i p_i\right)
      +\frac{\alpha}{B}\int X^4\,du-\rho-o(1),\qquad \rho=\frac{\sum_i b_i^2}{c}. \qquad\text{(2)}
```

Here and below all little-oh errors tend to zero as $B\to\infty$, uniformly in the window for fixed $A$ and fixed data.

For an integer $H\ge2$ let a bar denote averaging the translates by $0,\ldots,H-1$: $`\bar v_j=H^{-1}\sum_{i=0}^{H-1}v_{j-i}`$. Removing the entry at zero, using contraction on $\ell^2$ and then restoring it gives

```math
v_0^2+\|\bar v\|_2^2\le (1+3/\sqrt H)\|v\|_2^2,
```

since the removed mass alone contributes norm $|v_0|/\sqrt H$: square the bound $`\|\bar v\|_2\le(\|v\|_2^2-v_0^2)^{1/2}+|v_0|/\sqrt H`$. Apply this to the high rows in (1); for product rows apply ordinary contraction to $`u_p(s)=s^{-1/2}\sum_{u\in\mathcal B_s}p(z_u)`$, zero at nonpositive indices. The loss after normalization is $O_A(H^{-1/2})$ since the row kernels are fixed and bounded.

For clarity, define

```math
Q_H(T)=\frac1{BH^2}\sum_{i,j=0}^{H-1}\sum_{S>0}\frac1S
  \sum_{u\in\mathcal B_{S-i},\ v\in\mathcal B_{S-j}}T(z_u,z_v).
```

For a crossed row the normalized integrated squared norm of $\bar v$ differs from $`Q_H(K_W)`$ by $O_{A,H}(1/B)$. Indeed $x-y+i=x'-y'+j$ now gives sums $S-i,S-j$ after crossing. For a term of degree $m$, the common-denominator expression after orientation averaging is multiplied by

```math
\frac{(1-i/S)^{i_1+l_1}(1-j/S)^{j_1+k_1}}
 {(1-(i+j)/(2S))^{m+1}},
```

where $`(i_1,j_1),(k_1,l_1)`$ are row indices. This factor is $1+O_W(H/S)$ for $S>2H$; after multiplying by $1/S$ the errors are summable by the global cap. Smaller $S$ cost $O_{A,H}(1)$ before normalization. For product rows the factor is $S/\sqrt{(S-i)(S-j)}$ and the same estimate holds.

Now $`Q_H(K)\ge Q_H(K_0)`$ by pointwise comparison. Each low crossed row contributes at least $-O_{A,H}(1/B)$ by the same comparison with a square. Each $`Q_H(p_i\otimes p_i)`$ is at least $`2b_i P(p_i)-b_i^2-O_{A,H}(1/B)`$: complete the square for the averaged sum of $p_i$ in each shifted fiber, with weight $1/S$ on $2L\le S\le2N+H$. The weight sums to $B+O_H(1)$ and replacing $1/(s+i)$ by $1/s$ costs $O_{A,H}(1)$ before normalization.

Finally $`BQ_H(1)=\sum_{S\ge1}\bar r_F(S)^2/S`$. For any finitely supported sequence $q_s$ on positive integers,

```math
\int_0^\infty t\left(\sum_s q_se^{-st}\right)^2dt
 =\sum_{s,v}\frac{q_s q_v}{(s+v)^2}\le\sum_s\frac{q_s^2}{s},
```

using $`2q_sq_v\le q_s^2+q_v^2`$ and $\sum_{v\ge1}(s+v)^{-2}\le1/s$. With $q=\bar r_F$ the series inside the square is $G^2$ times $H^{-1}\sum_{j=0}^{H-1}e^{-jt}$. Dropping this factor in the integral costs $O_{A,H}(1)$ since $G(t)\ll_A t^{-1/2}$ by partial summation and $G(t)\ll e^{-t}$ for $t\ge1$. These estimates give (2) by taking $B\to\infty$ first, then $H\to\infty$.

## 4. Upper bound on each fiber

Take a positive number $T$ and a polynomial $e$ satisfying on the unit square

$$
 4(g-1)(K(z,w)-T)\le e(z)+e(w). \qquad\text{(3)}
$$

Write $C(z)=2(K(z,z)-T)+e(z)$. On a fiber of size $k$ without a double, each entry has two identical split coordinates counting itself and its reversal. Apply (3) to the other $k-2$ entries. The sum of all kernel entries is at most

```math
T k^2+\sum_{u\in\mathcal B_s} C(z_u)
       +\frac{k-2g}{2g-2}\sum_{u\in\mathcal B_s}e(z_u). \qquad\text{(4)}
```

This also holds for the empty fiber. Fibers with doubles have total harmonic weight $O_A(1)$ since $`\sum_{x\in A}1/x\lt \infty`$; the same is true of finitely many exceptional targets. Otherwise $k\le2g$ by evenness.

* **Coverage tests:** require $e\ge0$, obtaining $Q(K)\le T Q(1)+P(C)+o(1)$.
* **Growth tests:** allow $e\ge-2(g-1)T$. The last term of (4) is at most $(2g-k)kT$, so $Q(K)\le 2gTR+P(C)+o(1)$.

Let $`J=D+(2/c)\sum_i b_i p_i-C`$. Combining with (2) shows that the following expression is bounded above by $T Q(1)+o(1)$ for coverage, or $2gTR+o(1)$ for growth:

```math
P(J)+\frac{\alpha}{B}\int X^4\,du-\rho. \qquad\text{(5)}
```

## 5. A signed spectral correction

If $`J(z)=\sum_{j=0}^{12}q_j(1-z)^j`$, define its multiplier

```math
m(y)=\sum_{j=0}^{12}\frac{q_j}{(2j)!}\prod_{l=0}^{j-1}(y+(2l+1)^2).
```

We use a positive parameter $\tau$ and check the single polynomial condition

$$
 m(y)\ge m(0)-\alpha\tau\quad\text{for all } y\ge0. \qquad\text{(6)}
$$

To justify it, let $`Y_j(u)=\sqrt t\sum_{x\in F}(xt)^j e^{-xt}`$ with $t=e^{-u}$, so $Y_0=X$ and $`Y_{j+1}=Y_j'+(j+1/2)Y_j`$. Since $1-z=4xy/(x+y)^2$ on a pair, integration gives $BP((1-z)^j)=4^j\int Y_j^2/(2j)!$. By Plancherel, with the unitary transform using $e^{-i\xi u}$,

```math
BP(J)=\int_{\mathbb R}m(4\xi^2)|\widehat X(\xi)|^2\,d\xi.
```

Set $\mathcal D=m(-4\partial_u^2)-m(0)+\alpha\tau$. This quadratic form is nonnegative by (6). Let $\chi$ be a smooth cutoff equal to one on $I$, zero outside its one-unit enlargement, with uniformly bounded derivatives through order 24 (translate fixed smooth transitions). Expand nonnegativity on $`X-\sqrt\tau\,\chi`$. Since $X$ is uniformly bounded and $\mathcal D\chi=\alpha\tau$ on $I$, this gives

```math
BP(J)\ge (m(0)-\alpha\tau)BR+2\alpha\tau^{3/2}\int_I X-\alpha\tau^2 B-O_A(1). \qquad\text{(7)}
```

There is no bound on derivatives of $X$ needed for the error: move the differential operator onto $\chi$ in the cross term. All functions for the identity are smooth and rapidly decreasing for each finite $F$.

The tails of $X$ outside $I$ have bounded integral independently of the window. To the right use $X\ll_A\sqrt{Nt}$; to the left use $G(t)\le e^{-Lt/2}G(t/2)$. Hence we can replace $I$ by the line in (7). Adding $\alpha\int X^4$ and using

$$
 X^4-3\tau X^2+2\tau^{3/2}X=X(X+2\sqrt\tau)(X-\sqrt\tau)^2\ge0
$$

proves that (5) is at least

$$
 (m(0)+2\alpha\tau)R-(\rho+\alpha\tau^2)-o(1). \qquad\text{(8)}
$$

In fact the normalized integral of the displayed nonnegative remainder, multiplied by $\alpha$, may be retained on the lower-bound side.

## 6. Certificates and conclusions

The three `TESTS` in [check.py](check.py) specify $g$, $10^9 T$, the power coefficients of a polynomial $10^9 S$, the three integer targets $b_i$, the choice of $\tau$ and the desired ceiling in millionths. To specify $e$ compactly use the original angular polynomial $h$ below. Write $b_{\rm old}$ for the original `b`, $r_i$ for the original affine targets, $Z$ for the `diag` rows, and $`\mu_W=\sum c_{ij}(2(i+j)-1)!!`$ with $(-1)!!=1$. Then

```math
e(z)=\frac{\sum_{\rm high}D_W(z)-\sum_{W\in Z}D_W(z)+\sum_{W\in Z}\mu_W^2+2ab_{\rm old}+2\sum_i r_i p_i(z)-2gc}{c}-2K(z,z)-S(z).
```

That is, $e=h/c-S$ with $h$ in the unscaled source convention. The `diag` rows simply encode this polynomial; no old diagonal estimate is assumed. For coverage let $\tau=((2g+2)T-m(0))/(2\alpha)$. Then (8) implies

$$
 (2g+2)[r]-[r^2]\le (\rho+\alpha\tau^2)/T+o(1).
$$

For even $0\le r\le2g$, the left integrand equals $`4g\,\mathbf1_{r>0}`$ plus, when $g=3$, $4\mathbf1_{r=4}$. Odd exceptions cost $o(1)$. Divide by $4g$. For growth use the given $\tau$ and obtain

$$
 [r]\le\frac{\rho+\alpha\tau^2}{m(0)+2\alpha\tau-2gT}+o(1).
$$

The checks include positivity of the denominators. Finally $\int X=\sqrt\pi\sum_{x\in F} x^{-1/2}$ by the gamma integral. Cauchy–Schwarz on $I$ and the bounded tails give $`\sqrt\pi\sum_{x\in F}x^{-1/2}\le B\sqrt R+O_A(1)`$. Partial summation gives

```math
\frac12\int_L^N A(t)t^{-3/2}\,dt=\sum_{x\in F}x^{-1/2}-A(N)/\sqrt N+A(L-1)/\sqrt L.
```

The boundary terms are bounded, so a log-mean ceiling $M$ for $r$ gives a moving log-mean ceiling $2\sqrt{M/\pi}$ for $A(t)/\sqrt t$. This bounds the liminf by taking $L=1$, as claimed.

**Exact arithmetic.** The companion verifier forms all polynomials by integer or rational operations. It checks $K-K_0>0$, (3), the indicated lower bound on $e$ and (6) by Bernstein subdivision. For a polynomial of degree at most $n$ with power coefficients $u_j$ on $[0,1]$, scaled Bernstein ordinates are $`\sum_{j\le i}\binom ij j!(n-j)!u_j`$. Apply along both axes for the square. For (6) first substitute $y=x/(1-x)$ and multiply by $(1-x)^{12}$: now the scaled ordinates are just the power coefficients before substitution times $i!(12-i)!$. In both cases clear positive denominators. If necessary subdivide at the midpoint by adjacent averaging, using a common power of two to keep integers. Positivity of every subinterval's ordinates suffices by the nonnegative partition of unity. The final comparison uses Machin's formula $\pi=16\arctan(1/5)-4\arctan(1/239)$, truncating the two alternating series at eight and three terms respectively for a lower bound. See [research log](RESEARCH.md) for prior work and limits. $\square$
