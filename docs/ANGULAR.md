# An angular fourth-moment obstruction on the half-line

## 1. Statements

Put $r(n)=\#\{(a,b)\in A^2:a+b=n\}$, **ordered**, for $A\subseteq\mathbb N_0$.
Let $E=\{r=0\}$, $T=\{r=4\}$, $U=\{r\ge8\}$, $m_J=|A\cap[0,J)|$, and
$$
 \Pi_g(k)=\begin{cases}(k-2)(k-2g)& k\ge 2g+2,\\0&\text{otherwise.}\end{cases}
$$
There is an **absolute** $\delta>0$ such that, for all sufficiently large $N$,
**uniformly in $A$**, including finite sets that vary with $N$,
$$
  |E\cap[0,N)|+\sum_{n<N}\Pi_3(r(n))\ \ge\ \delta N.                 \tag{1}
$$
This is [`prefix_dichotomy`](../Erdos749/UpperGap.lean).
No growth, density or multiplicity hypothesis is imposed. In particular:

* If $r\le7$ eventually, then **$\overline d(A+A)\le1-\delta$**. A set
  with upper natural density of its sumset equal to one has $r\ge8$
  infinitely often. This is stronger than the corresponding statement
  about cofinite sumsets.
* If $r\le C$ eventually for some $C\ge8$, then
  $$
     (C-2)(C-6)\,\underline d(U)
       \ \ge\ \delta-(1-\underline d(A+A)).
  $$
  Thus for some absolute $\varepsilon_0>0$ every potential #749 witness
  with $\varepsilon\le\varepsilon_0$ has **positive lower density** of
  targets with at least eight representations. See
  [`lower_high_density` and `near_full_positive_tail`](../Erdos749/PositiveTail.lean).

The proof gives a different, **numerically stronger** gap for the lower
natural, upper logarithmic, and lower Abel densities. Define
$$
 b_5=\frac{149370817182564938988879219278360573001}
              {199995733007367001860593067113735263420}
      =0.746870020357\ldots ,
 \qquad
 b_7=\frac{297868678135529512732036435854499692713}
              {299984495455249289918477765585612715129}
      =0.992946911084\ldots .
$$
For $c=5,7$, under the eventual cap $r\le c$,
$$
 \underline d(A+A)\le b_c,\qquad
 \overline d_{\log}(A+A)\le b_c,\qquad
 \overline d_{\rm Abel}(E)\ge1-b_c .                                \tag{2}
$$
Here the log weights are $1/(n+2)$, normalized by $\log(N+1)$;
the Abel mass is $(1-x)\sum_{n\in S}x^n$ as $x\uparrow1$.
See [`cap_five_angular` and `cap_seven_angular`](../Erdos749/Angular.lean)
and [`Abel.five` and `Abel.seven`](../Erdos749/Abel.lean).
**The explicit $1-b_7$ is not asserted as the value of $\delta$ in (1).**

The underlying estimate is local on the logarithmic scale. Put
$$
 W(J,N)=\log\frac{N+1}{J+1},\qquad H_{J,N}(f)=\sum_{J\le n<N}\frac{f(n)}{n+2}
$$
and use a set in $H$ to mean its indicator. For every $p>b_7$ there is
$B_p\ge0$ such that for every $A$ and all $J\le N$,
$$
 \begin{split}
 (1-p) W(J,N)+\tfrac13 H_{J,N}(T)
 \le{}& H_{J,N}(E)+\frac{1001}{12000}H_{J,N}(\Pi_3\circ r)\\
       &+B_p\left(1+\frac{m_J^2}{J+1}\right).
 \end{split}                                                         \tag{3}
$$
See [`window_hole_tail`](../Erdos749/Tail.lean).
Two consequences with concrete coefficients, holding for **every** $A$
once $N$ is large, are
$$
 \begin{aligned}
 \tfrac{253}{125}\log(N+1)&\le
   8 H_{0,N}(E)+\tfrac{101}{100}H_{0,N}(\Pi_2\circ r),\\
 \tfrac{21}{250}\log(N+1)+4 H_{0,N}(T)&\le
   12H_{0,N}(E)+\tfrac{1001}{1000}H_{0,N}(\Pi_3\circ r).
 \end{aligned}
$$
For eventual cap $C\ge8$ a more precise explicit tradeoff is
$$
 12(\underline d(A+A)-b_7)+4\underline d(T)
 \le\tfrac{1001}{1000}(C-2)(C-6)\overline d(U).
$$
This last inequality has **upper**, not lower, density on the right.
See [`hole_six`, `hole_eight`](../Erdos749/Angular.lean)
and [`angular_high_density`](../Erdos749/Tail.lean).

## 2. Context and contribution

The qualitative implication “asymptotic basis implies $\limsup r\ge8$”
is **not** claimed as new. [Jana Hesse, *On representation counts of
asymptotic additive bases of order two*, v0.1.0, Theorem 1.1](https://raw.githubusercontent.com/azxer-gif/erdos-turan-lower-bound-8/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf)
already gives it, and gives thresholds
$12388040486119/50000000000000$ and $473745486119/75000000000000$
for the **upper Abel density of the holes**, forcing $\limsup r\ge6$
and $\ge8$ respectively. See also the
[versioned source repository](https://github.com/azxer-gif/erdos-turan-lower-bound-8/tree/17cf026ab0fbc9e91d472743cad5284777e017f6).
The present constants in (2) give larger hole thresholds, more than
$0.253$ and $0.007$ respectively, with the same Abel normalization.
Hesse's Theorem 1.2 includes a further parity term not present here;
we do **not** claim to dominate that whole inequality. Her Section 6.1 discusses
the $25\%$ barrier for specified finite moment relaxations without
modular gain. We exploit the actual geometry of a sum fiber rather
than simply increasing the order of those relaxations.

The two main additional ingredients are:

1. Each ordinary decomposition comes with **two orientations at exactly
   the same split angle**. We charge the corresponding diagonal terms
   twice. This permits a nonconstant kernel on pairs of angles.
2. We localize the estimate with an error depending on the **left**
   endpoint count, without assuming any cap. That endpoint term can
   itself be paid out of the arithmetic cost in (1). A bound on a
   logarithmic average from zero alone would not give (1).

The analytic proof below describes the finite certificate and the route
to the uniform estimate. The computer-generated coefficient data are
[`angles.json`](angles.json). The [integer verifier](angles.py) and the
Lean kernel check them separately. No optimizer, floating-point comparison
or numerical quadrature is a hypothesis.

## 3. Exact certificate identities

Fix $F\subset[J,N)$ finite. For $a,b\in F$ let $x=a+1,y=b+1$,
$s=x+y=n+2$ and $z=((x-y)/s)^2$. Write $\mathcal B_s$ for the ordered
pairs at this $s$. Define
$$
 P(f)=\sum_s\frac1s\sum_{u\in\mathcal B_s} f(z_u),\qquad
 Q(K)=\sum_s\frac1s\sum_{u,v\in\mathcal B_s}K(z_u,z_v),
 \qquad R=P(1),\quad Q=Q(1).
$$
A row is a polynomial $W(X,Y)=\sum c_{ij}(2X)^i(2Y)^j$.
For $d\in\mathbb Z$ form
$$
 \phi^W_d(t)=\sum_{x-y=d} W(tx,ty)e^{-(x+y)t/2}.
$$
The summation here and below is over the shifted set $1+F$. Introduce
$$
 A_{ij}(z)=(1-z)^{\min(i,j)}
       \sum_{2e\le|i-j|}\binom{|i-j|}{2e}z^e .
$$
This is the even part of $(1+u)^i(1-u)^j$ written in $z=u^2$. Expanding
finite sums, exchanging the second and fourth coordinates in an equality
of differences, and averaging the two orientations of each new sum pair,
we get
$$
 \int_0^\infty\sum_d(\phi^W_d)^2\,dt=Q(K_W),\qquad
 \int_0^\infty(\phi^W_0)^2\,dt=P(L_W),
$$
where, with $m=i+j+k+l$,
$$
 \begin{aligned}
 K_W(z,w)&=\sum_{i,j,k,l}c_{ij}c_{kl}\,m!\, A_{i,l}(z)A_{j,k}(w),\\
 L_W(z)&=\sum_{i,j,k,l}c_{ij}c_{kl}\,m!\, A_{i+j,k+l}(z),\\
 \mu_W&=\sum_{i,j}c_{ij}\,(2(i+j)-1)!! .
 \end{aligned}
$$
The empty double factorial is one. The factorial in the kernels is from
$\int_0^\infty t^m e^{-st}\,dt=m!/s^{m+1}$.
See [`Routing`](../Erdos749/Routing.lean),
[`RowWave`](../Erdos749/RowWave.lean),
[`Scoring`](../Erdos749/Scoring.lean).

The data consist of lists of rows $\mathcal U,\mathcal V,\mathcal Z$,
polynomials $T$, affine pairs $(p,r)$, and positive integers $a,b,c$
(unrelated here to the elements of $F$). Define
$$
 \begin{aligned}
 K &= \sum_{\mathcal U}K_W +\sum_T T\otimes T,\\
 K_{\rm lo} &= \sum_{\mathcal V} K_W + a^2 + \sum_{(p,r)}p\otimes p,\\
 \omega&=\sum_{\mathcal Z}\mu_W^2,\qquad
 B=b^2+\sum_{(p,r)}r^2,\\
 f&=\sum_{\mathcal U}L_W-\sum_{\mathcal Z}L_W+\omega+2ab+
         2\sum_{(p,r)}rp,\\
 h(z)&=f(z)-2gc-2K(z,z).
 \end{aligned}
$$
Here $(p\otimes p)(z,w)=p(z)p(w)$. For $(g,M)=(2,100),(3,1000)$
the supplied certificates satisfy, on $[0,1]^2$,
$$
 \omega\le ab,\qquad K-K_{\rm lo}\ge1,\qquad 0\le h\le c/M,\qquad
 4(g-1)(c-K(z,w))+h(z)+h(w)\ge0.                                    \tag{4}
$$
For each inequality the verifier checks nonnegative coefficients after
the substitution $z=u/(1+u)$, clearing by $(1+u)^{16}$, likewise for the
second variable. This is a Bernstein test including the endpoint $z=1$
by the leading coefficient. The exact price is $B/(4gc)=b_{2g+1}$.
See [`Data`](../Erdos749/Data.lean),
[`Bernstein`](../Erdos749/Bernstein.lean),
[`DataFive`](../Erdos749/DataFive.lean),
[`DataSeven`](../Erdos749/DataSeven.lean).
Repeated integer reductions are isolated as intermediate equalities;
Lean verifies the redundant tables, not merely the final price.

## 4. The analytic upper bound

We claim that for every integer $L\ge4$, uniformly in $J,N,F$,
$$
        P(f)-Q(K)\le B\,W(J,2N+L^2)+O(Q/L)+O_L(1).                   \tag{5}
$$
Constants may depend on the fixed certificate. The constant multiplying
$Q/L$ does not depend on $L$. This order of quantifiers is important.

**Smoothing.** Put $H=L^2$, $\lambda=1-1/L$ and average translates by
$0,\ldots,H-1$, denoting this by a bar. For a finite real sequence $v$,
$$
       \sum v_d^2 \ge \lambda\big(v_0^2+\sum\overline v_d^{\,2}\big).
$$
Indeed, remove the term at zero before using the contraction of the
average. The removed term contributes norm $|v_0|/\sqrt H$ to the
average, and a two-term square bound gives the claim. Apply this to
$\phi_d^W(t)$ and integrate. After crossing, the shifted equality of
differences becomes equality of sums with the two shifts attached. Product
rows $T\otimes T$ use the same contraction on the sequence
$s^{-1/2}\sum_{\mathcal B_s}T(z_u)$ without retaining a diagonal term.

For a common shifted denominator $S=s+i=s'+j$ the row integrals are
$1/S$ times continuous functions of the two split proportions and
$s/S,s'/S$. At ratios $(1,1)$ their high-minus-low difference is
$K-K_{\rm lo}\ge1$. By uniform continuity on the compact box where
both ratios are in $[1/2,1]$, it is nonnegative for sufficiently large
$S$ depending only on $H$ and the certificate. For the other $S$ there
are only boundedly many possible integer pairs and shifts, even without
a cap. The low rows use the same crossed squares (nonnegative), the
constant $a^2/S$, and for each affine pair the product
$S\,p(z)p(w)/(ss')$. Completing a square for the affine term yields
$2rP(p)-r^2W(J,2N+H)$ as a lower bound. Consequently, with
$\mathcal E_H=\sum_S \overline{|\mathcal B|}_S^{\,2}/S$,
$$
 \lambda\left(\sum_{\mathcal U}P(L_W)+a^2\mathcal E_H+
                   2\sum_{(p,r)}rP(p)\right)
       \le Q(K)+\sum_{(p,r)}r^2 W(J,2N+H)+O_L(1).
$$
See [`Smoothing`](../Erdos749/Smoothing.lean),
[`Profile`](../Erdos749/Profile.lean),
[`Tube`](../Erdos749/Tube.lean),
[`Envelope`](../Erdos749/Envelope.lean).

**Localization.** Write $G(t)=\sum_{x\in1+F}e^{-xt}$ and
$I=[1/(N+1),1/(J+1)]$. Then
$$
 R\le\int_I G^2\,dt + O(Q/L)+O_L(1),\qquad
 \lambda\int_I tG^4\,dt\le\mathcal E_H+O_L(1).
$$
For the first estimate use the exact Laplace expansion, bounding the
low-$t$ end by a count of all pairs divided by $N+1$ and the high-$t$
end using $x\ge J+1$. The endpoint estimate
$tG(t/2)^2\le\eta Q+4/\eta$ follows by weighted Young's inequality
term by term; take $\eta=1/L$. For the second estimate, the average of
$e^{-it}$ over the shifts is close to one at small $t$. Cauchy–Schwarz
for the resulting averaged coefficients and the elementary exponential
integrals give the claim; away from zero use $G(t)\le1/t$.
See [`Uniform`](../Erdos749/Uniform.lean) and
[`WindowLoss`](../Erdos749/WindowLoss.lean).

**Diagonal comparison.** Let $\tau=\sqrt{b/a}$ and
$V=\int_I(G-\tau/\sqrt t)^2\,dt$. For any row in $\mathcal Z$,
$$
      P(L_W)\ge\mu_W^2\left(\int_I G^2\,dt - V\right)
                    -O_W(Q/L)-O_{W,L}(1).
$$
Expand $\int_I(\phi_0^W-\mu_W\tau/\sqrt t)^2\ge0$. The error is controlled
by $\int_I(\phi_0^W-\mu_W G)/\sqrt t\,dt$, which is a boundary expression:
for $V_j=(2xt)^j e^{-xt}$,
$$
 \frac{d}{dt}(2\sqrt t\, V_j)
          =\frac{(2j+1)V_j-V_{j+1}}{\sqrt t}.
$$
Iterate and use the same endpoint estimate. Finally
$$
 a^2\int_I tG^4\,dt+b^2W(J,N)
        \ge2ab\int_I G^2\,dt+ab\,V
$$
because $(u^2-1)^2\ge(u-1)^2$ for $u\ge0$. This pays for the deviation
since $\omega\le ab$. Combining with smoothing gives (5): all linear
scores of bounded polynomials are $O(R)$, and the absolute raw quadratic
score is $O(Q)$, with $R\le Q$. Thus factors $1-O(1/L)$ cost $O(Q/L)$.
See [`Boundary`](../Erdos749/Boundary.lean),
[`Deviation`](../Erdos749/Deviation.lean) and
[`finite_upper_on`](../Erdos749/FiniteUpper.lean).

## 5. The split-angle lower bound

Write $\beta=2g+2$, $e_i=h(z_i)/(4g-4)$ for each ordered pair in a
fiber of size $r$, and $\Delta_i=c+2e_i-K(z_i,z_i)\ge0$. From (4),
$K(z_i,z_j)\le c+e_i+e_j$. For a fixed $i$, both $j=i$ and $j$ its
reversal give the **same** diagonal score. Except for the unique possible
central pair, these are distinct. Hence
$$
  \sum_{i,j}K(z_i,z_j)
    \le cr^2+2r\sum_i e_i-2\sum_i\Delta_i+
                    \Delta(0)1_{\text{central}}.
$$
Since $f(z_i)=\beta c+4g e_i-2\Delta_i$, the net lower bound on
the fiber score, up to that central error, is
$$
             c(\beta r-r^2)+2(2g-r)\sum_i e_i .
$$
The second term is nonnegative up to $2g$. Above that it loses at most
$c(r-2)(r-2g)/M$, using (4). A central pair is also the only way for
$r$ to be odd. These facts give the reward
$$
 L_g(0)=0,\qquad L_g(r)=\max\{4g,\beta r-r^2\}\quad(r>0)
$$
minus $(1+1/M)\Pi_g(r)$, with a bounded additional charge at central
pairs only. In particular $L_3(r)\ge12\cdot1_{r>0}+4\cdot1_{r=4}$.
See [`Orientation`](../Erdos749/Orientation.lean),
[`Rebate`](../Erdos749/Rebate.lean) and
[`FiniteLower`](../Erdos749/FiniteLower.lean).

## 6. Uniformity and conversion to natural density

Write $\mathcal P_N(A)=H_{0,N}(L_g\circ r-(1+1/M)\Pi_g\circ r)$ and
$Q_N=H_{0,N}(r^2)$. First suppose $A$ has no points below $J$.
Apply (5) with $F=A\cap[0,\lfloor N/2\rfloor)$, lowering the left cutoff
to the smaller endpoint if necessary. Its sums all lie below $N$.
At the top boundary, passage from $r_F$ to $r_A$ in the first moment
costs at most $\eta Q_N+O_\eta(1)$ by Young's inequality on a half-window;
the negative second moment can only help. The central-pair harmonic mass
is also $\le\eta Q_N+O_\eta(1)$: the square of the weighted sum over
the truncated set is controlled by its weighted pair energy, since
$1/(xy)\le2/(x+y)$ for $x,y\ge1$. These are finite,
uniform estimates; see [`GlobalCharge`](../Erdos749/GlobalCharge.lean).
We obtain
$$
 c\mathcal P_N(A)\le B W(J,N)+O(Q_N/L)+O_L(1).
$$
Pointwise completion of squares also gives
$2\mathcal P_N+Q_N\le(\beta^2+8g)W(J,N)$. For every $p>B/c$ combine
a sufficiently small positive multiple of this latter estimate with the
former and choose $L$ sufficiently large. This leaves **positive slack**
$\mathcal P_N+\gamma Q_N\le p W(J,N)+O_p(1)$ for some $\gamma>0$.
See [`restricted_pressure`](../Erdos749/Pressure.lean).

For arbitrary $A$, remove the elements below $J$ and use the preceding
inequality for the remaining set. Restoring elements can increase the net
reward by only a bounded amount per affected target, since the penalty
is nondecreasing and the reward bounded. For terms below $N/2$ only
old-old and old-new pairs enter this accounting. Above that the whole
harmonic mass is bounded. The charge is at most a fixed multiple of
$$
 1+\frac{m_J^2}{J+1}+
         m_J\sum_{\substack{b\in A\\J\le b<\lfloor N/2\rfloor}}\frac1{b+1}.
$$
The last term can be absorbed by the available slack plus
$O_p(m_J^2/(J+1))$: if $F$ denotes these new elements,
$(J+1)(\sum_{b\in F}1/(b+1))^2\le2Q_N(A\setminus[0,J))$.
The resulting [`pressure_window`](../Erdos749/BandPressure.lean)
is uniform in $A,J,N$. For $g=3$ this gives (3) after division by $12$.
See also [`Miss`](../Erdos749/Miss.lean) and
[`CrossBudget`](../Erdos749/CrossBudget.lean).

**From (3) to (1).** Denote the left side of (1) by $J_N$. If $2J\le N$
then $m_J^2\le14J+J_N$, by counting old sums and using $r\le7+\Pi_3(r)$.
Apply (3) with $p=993/1000$. Drop the nonnegative level-four term and
bound the weighted costs by $J_N/(J+1)$. For some absolute $B_0\ge0$,
$$
 \tfrac7{1000}W(J,N)\le15 B_0+(1+B_0)J_N/(J+1).
$$
Choose a fixed integer $L$ with $\log(L+1)>1000(16B_0+1)$ and put
$J=\lfloor N/(2(L+1))\rfloor$. For $N\ge2(L+1)$ the width is at least
$\log(L+1)$, so $J_N\ge J+1\ge N/(2(L+1))$. This yields (1).
The choice is deliberately coarse and not evaluated numerically.
[`PrefixCost`](../Erdos749/PrefixCost.lean),
[`UpperGap`](../Erdos749/UpperGap.lean).

**From the window bounds to (2).** Under the corresponding eventual cap
the penalty is finitely supported, and $m_J^2/(J+1)=O_A(1)$ by the
global cap obtained after allowing the finite exceptions. For each
$p>b_c$ the window bound becomes
$$
 H_{J,N}(A+A)+u H_{J,N}(T)\le pW(J,N)+O_{p,A}(1),
 \qquad u=0\ (c=5),\quad u=1/3\ (c=7).
$$
This gives the log bound and then the lower natural bound by partial
summation. For the Abel bound integrate $V_S(x)/(1-x)$, where
$V_S(x)=(1-x)\sum_{n\in S}x^n$, over
$[1-1/(J+1),1-1/(N+1)]$. The integrand is at most
$J+\sum_{J\le n<N,\ n\in S}x^n+(N+1)x^N$. Its integral is at most
$H_{J,N}(S)+3$. The integral of $1/(1-x)$ is $W(J,N)$. Thus for
every $p>b_c$ every sufficiently wide such arc contains $x$ with
$V_E(x)>1-p+uV_T(x)$ (use an intermediate price between $b_c$ and $p$).
This proves the Abel claim, with the stronger arc conclusion.
[`Windows`](../Erdos749/Windows.lean),
[`AbelWindow`](../Erdos749/AbelWindow.lean),
[`Abel`](../Erdos749/Abel.lean).

## 7. A smaller independent certificate

The auxiliary cubic
$$
 W(X,Y)=13-2X+10Y-2Y^2-6XY+4XY^2
$$
has $K_W\equiv315$ and $\mu_W=37/2$, for gain
$\kappa=(37/2)^2/315=1369/1260$. A direct tangent and shift-remainder
argument proves, for $b\ge4,J\ge0,p>(b-\kappa)^2/4$, uniformly for every
$A$ at all sufficiently large $N$,
$$
 H_{0,N}(b r-r^2+J1_{\{2a:a\in A\}})\le p\log(N+1).
$$
In particular [`uniform_hole_tail`](../Erdos749/Tradeoff.lean)
gives for any $\eta>0$
$$
 (323279/6350400-\eta)\log(N+1)+4H_{0,N}(T)
       \le12H_{0,N}(E)+H_{0,N}(\Pi_3\circ r).
$$
This has a smaller gap but no factor $1.001$ on the excess. It does not
improve Hesse's numerical Abel thresholds. See
[`Kernel`](../Erdos749/Kernel.lean),
[`Tangent`](../Erdos749/Tangent.lean) and
[`certificate.py`](certificate.py).
