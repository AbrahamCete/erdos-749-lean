# Arbitrary affine reuse cannot create the growth exponent

Let $p\ge2$ be an integer. Let $Z_j\subset[0,p^j)\cap\mathbb Z$ be any
finite sets, not necessarily nested. Assume uniformly bounded **ordered**
sum representations:
$$
 r_{Z_j}(m)=\#\{(x,y)\in Z_j^2:x+y=m\}<2^{k+1}
 \quad\text{for all }j,m.
$$
Write $z_j=|Z_j|$. For a fixed integer $R\ge0$, let $e_0=z_0$ and let
$$
 e_{j+1}=\min_{|\mathcal L|\le R}
 \left|Z_{j+1}\setminus\bigcup_{\ell\in\mathcal L}\ell(Z_j)\right|,
 \qquad \ell(y)=ay+b,\quad a,b\in\mathbb R.
$$
Thus $e_j$ counts the fewest points that must be supplied separately at
level $j$. Maps are chosen anew at **each** step; one may discard any
points, use nonintegral contractions, reflections, arbitrary translations,
or coefficients of unbounded height. The minimum exists since the costs
are nonnegative integers. Nothing about computational generation is assumed.

## Two results

**Growth exponent.** For every $\theta>1$ there is $K=K(p,k,R,\theta)$
such that for every $n$,
$$
 z_n\le K\theta^n\left(1+\max_{0\le i\le n} e_i\right).             \tag{1}
$$
In particular,
$$
 \limsup_{n\to\infty}\frac{\log(1+z_n)}{n+1}
 =
 \limsup_{n\to\infty}\frac{\log(1+e_n)}{n+1}.                      \tag{2}
$$
For $Z_j=A\cap[0,p^j)$, bounded $e_j$ implies that for every positive
integer $u$ there is $C_u$ such that $|A\cap[0,N)|^u\le C_u N$ for all $N$.
This rules out even a fixed positive polynomial growth rate, not just
the critical exponent $1/2$.

**Critical scale.** For every $c>0$ there are $s\ge1$ and $\delta>0$
such that for all large $n$,
$$
 z_n\ge c p^{n/2}\ \Longrightarrow\
 \exists j\in[n-s+1,n]\quad e_j>\delta p^{j/2}.                    \tag{3}
$$
Consequently, if $A$ has bounded representations and
$\underline d(A+A)>0$, then every sufficiently late window of $s$
steps of its prefix sequence contains such a $j$. That *same* $j$
defeats every menu of $R$ real affine maps. Conversely, if
$e_j=o(p^{j/2})$ then $\overline d(A+A)=0$. This last conclusion
does **not** follow from exponent equality: a factor such as $1/j$ is
invisible in (2). The proof of (3) uses a separate finite-window estimate.

Lean namespace `Erdos749.Affine`:

- [`finite_peak`](../Erdos749/InnovationCost.lean)
  and [`entropy_identity`, `prefix_entropy`, `bounded_innovation_subpower`](../Erdos749/AffineEntropy.lean);
- [`finite_affine`](../Erdos749/LineWindow.lean)
  and [`final_level`, `syndetic_affine`, `affine_zero`](../Erdos749/AffineInnovation.lean).
  In (3) use $z_j\le\sqrt{2^{k+2}p^j}$ by counting sums.

The conclusion concerns approximate **affine** recycling. It does not
exclude arbitrary nonlinear encodings, or show that the innovations
required by (3) are impossible. The problem is not settled by these
results.

## Proof

### 1. Compress the slopes of long compositions

Every lattice incidence of a real affine line can be retained using a
rational line: two distinct integral inputs with integral outputs fix
rational coefficients, and in the remaining case use a constant.
Thus we may work over $\mathbb Q$. Over $r$ consecutive steps, a
nonexceptional point is obtained by one of at most $R^r$ rational lines
from the initial set. If at most $E$ points per step are exceptional,
the total number of their descendants and new exceptions at the end
is at most $(R+1)^r E$, by $E_{i+1}\le R E_i+E$.

For $q\ne0$ write $v(q)=(v_l(|q|))_l$ for its prime valuation vector,
viewed in $\mathbb Q^{\mathbb N}$ with zero at nonprimes; set $v(0)=0$.
The profiles of all composite slopes lie in the span of at most $Rr$
vectors, one per **individual map**, since nonzero slopes multiply.
A composition with slope zero causes no difficulty.
[`RealLines`](../Erdos749/RealLines.lean),
[`Profiles`](../Erdos749/Profiles.lean),
[`LineChain`](../Erdos749/LineChain.lean).

**Counting lemma.** Fix $u,R\in\mathbb N$. In any rational valuation
space spanned by at most $Rr$ vectors, the number of slopes
$q=0$ or $|q|=a/b$ with $1\le a,b\le 2^{ur}$ is $\exp(o(r))$, uniformly
in the generators. More precisely, given $\theta>1,\varepsilon>0$,
it is at most $\varepsilon\theta^r$ for every sufficiently large $r$.
[`slope_rate`](../Erdos749/SlopeRate.lean).

*Proof.* Project to a set $I$ of at most $Rr$ coordinates injective on
the space. To do this, pick any coordinate not vanishing identically,
restrict to its kernel and induct on the dimension. There is no bound
on the primes or the number of primes in the original generators.
[`Coordinates`](../Erdos749/Coordinates.lean).

For an integer $D\ge1$ give coordinate $l$ weight $w_l=1$ for $l<2^D$
and $D$ otherwise. For $1\le a\le2^{ur}$,
$\sum_{l\in I}w_l v_l(a)\le ur$ by unique factorization. For $0<\rho<1$,
the number $C$ of possible unsigned codes for such $a$ satisfies
$$
 C\rho^{ur}
 \le\prod_{l\in I}(1-\rho^{w_l})^{-1}
 \le (1-\rho)^{-2^D}(1-\rho^D)^{-Rr}.
$$
The first inequality is just the product of geometric series; finite
series suffice. Two codes (numerator and denominator) and one sign bit
distinguish the nonzero slopes, by injectivity of the projected
*differences* of the codes. Thus there are at most
$$
 1+2(1-\rho)^{-2\cdot2^D}
 \left(\frac{(1-\rho^D)^{-R}}{\rho^u}\right)^{2r}
$$
slopes. Choose $\rho$ close enough to one, then $D$ large enough, to make
the exponential base smaller than $\theta$. This proves the lemma.
In particular, arbitrarily large prime factors can cancel along paths:
a cutoff on individual **steps** in place of the composed slopes would
not be justified.
[`PrimeCode`](../Erdos749/PrimeCode.lean),
[`PrimeBudget`](../Erdos749/PrimeBudget.lean),
[`SlopeCounting`](../Erdos749/SlopeCounting.lean).

### 2. Bound the contribution of the other slopes

Write $H=2^{ur}$. Suppose $F,X\subset[0,N)$ are integer sets and
$F$ has cap $<2^{k+1}$. On one path with slope $a$ not expressible in
absolute value as a ratio of positive integers at most $H$, let
$G=F\cap(aX+b)$. Then
$$
 |G+G|\le\lfloor 2N/H\rfloor+1.
$$
Indeed, for each $s\in G+G$ choose $t\in X+X$ with $s=at+2b$. If
$|a|\ge1$, two distinct such sums in one $s$-bin of length $H$ have both
$0<|\Delta t|\le|\Delta s|\le H$, a contradiction. For $|a|<1$ use
$t$-bins instead. A constant line has at most one hit.
Thus for $H\le N$,
$$
                 |G|^2 H \le 3\cdot 2^{k+1}N.
$$
Choose $u$ with $2^u\ge4R^2$. The union of these contributions over
all paths has size at most $2^{-r}\sqrt{3\cdot2^{k+1}N}$. If instead
$H\ge N$, each path of this kind has at most **one point**, by the
same argument before forming sums.
[`SlopeSpacing`](../Erdos749/SlopeSpacing.lean),
[`SlopeDiscard`](../Erdos749/SlopeDiscard.lean),
[`PathBudget`](../Erdos749/PathBudget.lean).

### 3. Count repeated labels at half the cap

For $F$ with cap $<2^{k+2}$, suppose every subset with cap $<2^{k+1}$
has size at most $B$. Suppose outside $J$ each $x\in F$ can be written
$x=s+t$, with $s\in S,t\in T$ rational labels. Then
$$
                  |F|\le |S|+2|T|^2 B+|J|.                        \tag{4}
$$
Choose one representation per point. For each fixed $s$, retain only
the largest point without charge. Every other point $x$ has $x+d\in F$
for a positive integer $d=t'-t$ among at most $|T|^2$ differences.
For each such $d$ separate the lower endpoints by the parity of
$\lfloor x/d\rfloor$. On either class $L$ one has
$2r_L(m)\le r_F(m+d)$: shift either summand by $d$; the two images are
disjoint because the quotient parity flips. Thus each class has size
at most $B$. This gives (4), including rational shifts.
[`RationalSplit`](../Erdos749/RationalSplit.lean);
see also [the modular form](PROJECTIONS.md).

For compositions take $X=Z_{n-r}$ and put the expensive-slope points
and exceptional descendants into $J$. For all other paths the labels
$s$ are the products of a low-height slope with an element of $X$; the
labels $t$ are intercepts. For fixed $u$, the counting lemma gives
$|S|\le\exp(o(r))|X|$ and the path bound gives $|T|\le R^r$.
[`LineBudget`](../Erdos749/LineBudget.lean).

### 4. A fixed horizon at the critical scale

Fix $\theta>1$ and a desired saving $\varepsilon>0$. There exist
$N_0,s,\delta$ with $s\ge1,\delta>0$ such that, if $N\ge N_0$,
$n\ge s$, $M\ge\sqrt N$, and for $1\le j\le s$
$$
 Z_{n-j}\subset[0,N),\qquad z_{n-j}\theta^j\le M,\qquad
 e_{n-j+1}\le\delta M,
$$
then every $F\subset Z_n\cap[0,N)$ of cap $<2^{k+1}$ satisfies
$|F|\le\varepsilon M$. The past sets need no cap.

Induct on $k$; at $k=0$ at most one point is possible. For the step to
$k+1$, fix $u$ as in Section 2 and then $r$ long enough that the low labels cost
at most $\varepsilon M/4$ and the high-slope points cost at most
$\varepsilon M/4$ (take $N_0\ge2^{ur}$). Impose
$\delta\le\varepsilon/(4(R+1)^r)$ to pay for exceptional descendants.
Now the induction hypothesis can be used on **subsets of the same
final level** with accuracy $\varepsilon/(4(2R^{2r}+1))$. Increase the
horizon and threshold to the maximum of the two requirements, and
decrease $\delta$ if necessary. Equation (4) pays for everything.
[`LineWindow`](../Erdos749/LineWindow.lean).

Set $\theta=\sqrt p$, $N=p^n$ and $M=B\theta^n$ with $B\ge1$ an upper
bound for all $z_i/\theta^i$. This proves (3) using accuracy $c/(2B)$.
For prefixes $Z_j=A\cap[0,p^j)$, positive lower density of $A+A$ supplies
the hypothesis of (3) at every large $n$ by the elementary prefix count.
Conversely, if $e_j=o(p^{j/2})$, (3) forces $z_n=o(p^{n/2})$.
Interpolation between powers of $p$ gives $|A\cap[0,N)|=o(\sqrt N)$
and hence $|(A+A)\cap[0,N)|=o(N)$.
[`Threshold`](../Erdos749/Threshold.lean),
[`BranchDensity`](../Erdos749/BranchDensity.lean).

### 5. A proportional horizon for the exponent

Here $r$ is a small positive fraction of $n$, not fixed. Suppose
$B\ge1$, $e_i\le B$ for $1\le i\le n$, and $z_j\le B\theta^j$ for
$j<n$. For each $k$ there are $1\le\beta_k<\theta$ and $n_k$ such that,
for all $n\ge n_k$, every cap-$<2^{k+1}$ subset of $Z_n$ has size at most
$B\beta_k^n$. All these choices are independent of $B$ and of the maps.

Take $\beta_0=1$. Given $\beta=\beta_k$, take $\sigma=\sqrt\theta$
and choose an integer $d\ge1$ so
$\sigma(R+1)^2\le(\theta/\beta)^d$. Put $r=\lfloor n/d\rfloor$, and
choose $u$ so large that $2^u\ge p^{2d}$. Then $2^{ur}\ge p^n$ for
$n\ge d$, so the high-slope paths cost at most $R^r$ points. For large
$n$ the low-height slopes number at most $\sigma^r$. By (4) and the
preceding cap bound,
$$
 \begin{aligned}
 |F|
 &\le \sigma^r B\theta^{n-r}+2 R^{2r} B\beta^n+(R+1)^r B+R^r\\
 &\le \sigma^r B\theta^{n-r}+4(R+1)^{2r} B\beta^n
 \le 5B\theta^n/\sigma^r.
 \end{aligned}
$$
Since $r=\lfloor n/d\rfloor$, this is at most $B\beta_{k+1}^n$ for
large $n$ with $\beta_{k+1}=\theta/\sigma^{1/(2d)}<\theta$.
[`GeometricRates`](../Erdos749/GeometricRates.lean),
[`PathGrowth`](../Erdos749/PathGrowth.lean),
[`PathExponent`](../Erdos749/PathExponent.lean).

Apply this improvement by strong induction on $n$, enlarging $B$ by a
fixed factor to absorb the initial levels, to get (1). For (2) one
direction is $e_n\le z_n$; in the other, any exponential rate strictly
above that of the innovations bounds all past $e_i$ up to a constant
factor. Use (1) with $\theta$ arbitrarily close to one.
[`Entropy`](../Erdos749/Entropy.lean).

## Reproducible checks and limits

[`affine_probe.py`](affine_probe.py) enumerates rationalized line hits,
optimal one- and two-map costs for all $1,910$ six-point Sidon sets in
$[0,24)$, and an example where **every** individual slope has height
above $512$ but $27$ distinct final slopes have height at most $512$.
The [output](affine_probe.txt) illustrates the arguments, not a proof of
a limiting assertion. The proofs use no enumeration of the maps.
