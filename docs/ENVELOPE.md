# A sharp short-pair threshold for mixed companions

**The distinction is polynomial versus superpolynomial, not finite
versus infinite multiplicity of each fixed difference.** With only
polynomially many short pairs, any bounded-representation host admits
disjoint companions of growth exponent arbitrarily close to $1/2$,
with bounded self and mixed representations. Under **any** prescribed
superpolynomial allowance one can instead build a single host of ordered
cap four against which **every** bounded mixed companion has uniformly
subpower growth. This host has only finitely many copies of each nonzero
difference.

## Statements

All sets lie in $\mathbb N_0$. Write $B(X)=|B\cap[0,X)|$,
$r_{D,B}(n)=|(n-D)\cap B|$, $r_D=r_{D,D}$, and
$$
      Q_D(X)=\#\{(x,y)\in D^2: 0<|x-y|<X\}.
$$
Both orientations count. The endpoints have **no** cutoff. An upper
bound on $Q_D(X)$ means that every finite subset of this set of pairs
satisfies the bound; this excludes infinite values without using
cardinal arithmetic. We call $B$ a companion of $D$ if $r_{D,B}$ is
bounded.

**Theorem A (positive).** Let $p\ge0$ be an integer. If
$r_D$ is bounded and $Q_D(X)\ll X^{p+1}$, then for every integer $g\ge1$
there is a set $B$ disjoint from $D$ with
$$
 \boxed{r_B\le2g,\quad r_{D,B}\le2g+1+(4g+2)p,\quad
          B(X)\gg X^{g/(2g+1)}\quad\text{for all sufficiently large }X.} \tag{1}
$$
In the linear case $p=0$, **no assumption at all on $r_D$ is required**.
The constants in the two caps do not depend on the implied constant in
the bound for $Q_D$. In particular:
* Any host with $r_D\le3$ has $Q_D(X)\le4X$, hence admits (1) with
  mixed cap $2g+1$. For $g=1$ the response is Sidon and has
  $B(X)\gg X^{1/3}$, with mixed cap three instead of two in the
  [quartic-growth companion theorem](TRAPS.md#3-below-four-greed-works).
* If the host has cap $c$, the union $D\cup B$ has cap at most
  $c+2(2g+1+(4g+2)p)+2g$ by expanding its convolution.
* For every $\beta<1/2$ one can choose $g$ to achieve
  $B(X)\gg X^\beta$. The price is a cap depending on $\beta$.
  There is **no passage to the endpoint** $1/2$ in (1).

[Lean: `Partner.partner`, `polynomial`, `linear`, `below_four`](../Erdos749/PartnerPositive.lean).
The growth statement is encoded as $X^g\le C B(X)^{2g+1}$.

**Theorem B (negative).** Let $\varphi:\mathbb N\to\mathbb N$ tend to
infinity, however slowly. There is a single $D$ with
$$
     r_D\le4,\qquad Q_D(X)\le X^{\varphi(X)}
          \quad\text{for all sufficiently large }X                     \tag{2}
$$
such that for **every** companion $B$ of $D$, every integer $a\ge1$,
all sufficiently large $X$ and every $u\ge0$,
$$
                     |B\cap[u,u+X)|^a\le X.                            \tag{3}
$$
There is no self-cap assumption on $B$. Even so, the construction
allows the infinite sparse-word companions in [TRAPS.md](TRAPS.md).
[`Envelope.superpolynomial`](../Erdos749/EnvelopeSlow.lean).

**Exact threshold.** For nondecreasing $\varphi$ and an integer $c\ge0$,
there exists a host satisfying (2) with cap $c$ in place of four
and (3) for all companions **if and only if**
$$
                         c\ge4 \quad\text{and}\quad
                         \varphi(X)\longrightarrow\infty .
$$
[`Envelope.threshold`](../Erdos749/EnvelopeThreshold.lean).
Indeed, if $\varphi$ is bounded, enlarge the implicit constant to
cover the finitely many initial cutoffs, then apply (1) with $g=1$.
If $c\le3$, use the linear case. Either yields a companion violating
(3) with $a=6$. The envelope class is sharp; this is **not** a
classification of each individual host of superpolynomial volume.

### Comparison

The exponent $g/(2g+1)$ for a $B_2[g]$ sequence **by itself** is
classical: see [Cilleruelo, *A greedy algorithm for $B_h[g]$
sequences*](https://arxiv.org/abs/1601.00928) at $h=2$ and
[Pliego, *On the Erdős–Turán conjecture and the growth of $B_2[g]$
sequences*](https://arxiv.org/abs/2405.04154). Pliego also controls a
third summand, a different requirement. The point of Theorem A is the
simultaneous guarantee **against a prescribed infinite host**, with a
budget tied to the exponent of its entire short-pair volume. No
theorem of either paper is needed by the proof. No priority claim
about the general literature is needed for the statements here.

## Proof of Theorem A

### 1. Two local bounds and one global incidence bound

Choose integers $c,d$ such that $Q_D(X)\le d X^{p+1}$ and, for all
$L,n$, each of the following sets has size at most $cL$:
$$
                 D\cap[0,2L^2),\qquad (n-D)\cap[0,2L^2).
$$
A self cap $C$ gives this with $c=2C+1$. Indeed the two sets have
the same cap by restriction and reflection, and their self-sums
occupy fewer than $4L^2$ possible positions for $L>0$. When $p=0$
the short-pair count alone suffices: $m$ elements in an interval of
length $2L^2$ give $m(m-1)\le2dL^2$, hence $c=d+2$ works. Finally
$r_D\le3$ allows at most two presentations of each positive
difference, proving the special bound $4X$.
[`of_cap`](../Erdos749/PartnerLocal.lean) ·
[`of_linear`](../Erdos749/PartnerLinear.lean) ·
[`low`](../Erdos749/PartnerPairs.lean).

Let $F$ be the current finite response, $m_n=r_{D,F}(n)$ and
$I\subset[0,2L^2)\setminus F$ a set of candidates. Suppose
$F\subset[0,2L^2)$. For every finite set $T$ of targets,
$$
   \sum_{x\in I}\ \sum_{\substack{n\in T\\ n-x\in D}} m_n
                         \ \le |F|\,d(2L^2)^{p+1}.                    \tag{4}
$$
For each $e\in F$ with $n-e\in D$, send $(x,n)$ to
$(n-x,n-e)$. These form ordered short pairs, and the map is
injective for fixed $e$. This is where an average over all gaps,
rather than a bound on each gap, is sufficient.
[`line` and `level_sum`](../Erdos749/PartnerIncidence.lean).

### 2. Scales and potentials

Put $k=2g+1+(4g+2)p$. Take successive values $u=1,2,4,\dots$ and
at each scale set
$$
 \begin{aligned}
 \lambda &=512+64c+128d\,2^{p+1},\qquad R=u^{2g},\\
 z&=\lambda u,\qquad L=\lambda z R,\qquad H=L^2,\qquad y=100u^2 .
 \end{aligned}
$$
We will append $R$ elements of $[H,2H)$ one at a time. The old
response is below $H/2$ and has size at most $R$. Write $q_n$ for
its current **unordered** self count, including a possible diagonal,
i.e. $q_n=\lceil r_F(n)/2\rceil$. Throughout the block maintain
$m_n\le k$, $q_n\le g$. After $i$ additions maintain also
$$
 \begin{split}
  W_z(m)&=(1+z)^m-1-zm,\\
  \sum_{n\in T} W_z(m_n)&\le(R+i)z^{k+1}
                   \qquad\text{for every finite }T,\\
  \sum_{H\le n<4H}(1+y)^{q_n}&\le3H+i\,100yR.                           \tag{5}
 \end{split}
$$
At the start of the first block $F=\varnothing$. At a later block no
old self-sum lies in the band, giving $3H$. Doubling $z$ multiplies
$W_z(m)$ by at most $2^m\le2^k$, so the previous mixed bound carries
over. Dropping the linear term in $W_z$ is essential: $D$ can be
infinite, but a single match costs zero.
[`binomial` and `scale`](../Erdos749/PartnerPotential.lean) ·
[`advance`](../Erdos749/PartnerBlock.lean).

The arithmetic uses
$$
 4(2R+cL)\le H,\quad 16zRc\le L,\quad
 16 R z^2 d\,2^{p+1} H^p\le z^{k+1},\quad
 100R\le(1+y)^g,\quad100yR^2\le H.                                    \tag{6}
$$
For the third inequality, $H^p=\lambda^{4p}u^{(4g+2)p}$ and
$\lambda R H^p\le z^{k-1}$. These identities explain the price
$(4g+2)p$ of a polynomial allowance.
[`allowance` and `format`](../Erdos749/PartnerRoom.lean).

### 3. A legal next element always exists

Use $I=[H,2H)\setminus(D\cup F)$, which has size at least $3H/4$.
For $x\in I$ the increase of the mixed weight over $T$ is exactly
$$
  \Delta_T(x)=\sum_{\substack{n\in T\\n-x\in D}}
                   \big(z W_z(m_n)+z^2m_n\big).
$$
By the local bound for $n-D$, (4), (5) and (6),
$$
 \sum_{x\in I}\Delta_T(x)
   \le zcL\cdot 2Rz^{k+1}+ z^2\cdot 2R\,d(2H)^{p+1}
   \le \tfrac14 H z^{k+1}.
$$
At most $H/4$ candidates can have $\Delta_T(x)\ge z^{k+1}$ for
**some** finite $T$: choose one offending set per bad candidate and
apply the same inequality to their finite union. Every remaining
candidate preserves the mixed bound in (5) and the cap $k$. Indeed
raising a count $k$ to $k+1$ would itself cost
$z((1+z)^k-1)\ge z^{k+1}$.
[`fee_bound` and `over_bound`](../Erdos749/PartnerAverage.lean).

For the self bound consider
$$
   S(x)=\sum_{\substack{H\le n<4H\\n\in x+(F\cup\{x\})}}
                  (1+y)^{q_n}.
$$
Each target is affected by at most $|F|+1$ choices of $x$. Therefore
$\sum_{x\in I}S(x)\le(2R+1)4H\le12RH$. At most $H/4$ choices have
$S(x)\ge100R$. For the others, no affected count was already $g$ by
(6); each rises by at most one, so the self potential increases by at
most $100yR$. No self-sum outside the band is affected. Thus some
$x$ satisfies **both** tests, with no deletion or independence
assumption.
[`one_more`](../Erdos749/PartnerSelf.lean) ·
[`costly_bound`](../Erdos749/PartnerTax.lean) ·
[`choose`](../Erdos749/PartnerChoose.lean) ·
[`growing.step`](../Erdos749/PartnerGrow.lean).

In the increasing union the two caps persist, since violations
involve finitely many summands. For $2H\le X<2H_{\rm next}$ the
current block contributes $R$ points, and
$$
           (2H_{\rm next})^g=(2\lambda^4\,2^{4g+2})^g R^{2g+1}.
$$
This gives (1) on the entire half-line after the first block.
[`count_growth`](../Erdos749/PartnerCount.lean).

## Proof of Theorem B

Use the [reserved diameter bands and orientations](TRAPS.md#1-reflections-orientations-and-the-number-four)
from the sharp logarithmic obstruction. For a nondecreasing
$f:\mathbb N\to\mathbb N$ tending to infinity, allow a clean falling
template $T$ only if for **each** positive gap $h$ in $T$,
$$
                         T\subset[0,h^{\lfloor f(h)/|T|\rfloor}),\qquad |T|\le f(h).       \tag{7}
$$
Store one reflected copy of each allowed template, never a second
copy under the same template index. Use successively larger reserved
addresses: when the old prefix is below $w$, a new copy occupies
$[3w,4w)$, with the intervening cross gaps reserved. The orientation
argument gives $r_D\le4$ as before.
[`allowed`](../Erdos749/EnvelopeList.lean) ·
[`host_cap` and `stores`](../Erdos749/EnvelopeStack.lean).

**Counting short pairs.** Every pair at distance below $X$ between
two different blocks has both endpoints below $2X$: at the later
placement $2w<X$. Every pair inside a block comes from a template
satisfying (7) for some $h<X$. Thus, with $s=f(X)$, its template has
size $i\le s$ and lies in $[0,X^{\lfloor s/i\rfloor})$.
There are at most $X^{i\lfloor s/i\rfloor}\le X^s$ such templates
for each $i>0$; each contributes at most $s^2$ pairs. For $X\ge2$,
$$
        Q_D(X)\le(2X)^2+(s+1)X^s s^2\le X^{4s+5}.                    \tag{8}
$$
Choose $f(X)=\max(0,\lfloor(\min_{j\ge X}\varphi(j))/4\rfloor-2)$.
Then (8) gives the requested envelope eventually, without any
monotonicity requirement on $\varphi$.
[`contains`](../Erdos749/EnvelopeLedger.lean) ·
[`volume`](../Erdos749/EnvelopeVolume.lean) ·
[`slim`](../Erdos749/EnvelopeSlow.lean).

**Counting companion points.** Suppose $r_{D,B}\le k+1$. In a
window of length $2^{ja}$, translate $B$ back to $[0,2^{ja})$
and split it into $2^j$ residue classes. In any one class the gaps
are at least $2^j$. When $a\ge1$ and $f(2^j)\ge a(k+2)$, any clean falling
$(k+2)$-set there would satisfy (7), so its reflected copy in $D$
would force $k+2$ mixed representations. The [dyadic bound](TRAPS.md#2-dyadic-counting-with-exceptional-bands)
applies in each class, giving
$$
        |B\cap[u,u+2^{ja})|\le 2^j(1+5ja)^k \qquad\text{for all }u.
$$
Now use $4a$ in place of $a$ and round $X$ up to the next such power.
For large $j$, the polynomial is at most $2^j$, and
$2^{2ja}\le2^{4(j-1)a}\le X$. This proves (3).
[`windows`](../Erdos749/EnvelopeBands.lean) ·
[`uniform`](../Erdos749/EnvelopeSmall.lean).

## Quantitative sharpness at cap four

Fix $p\ge0$. Let $K_p$ be the smallest mixed budget guaranteed
against every $D$ with $r_D\le4$ and $Q_D(X)\ll X^{p+1}$, if the
response must be disjoint, Sidon, and have $B(X)\gg X^{1/3}$.
Then
$
     \left\lfloor(p+1)/4\right\rfloor\le K_p\le 6p+3 .
$
The upper bound is (1). For $4(k+2)\le p+1$, take a **constant**
catalogue parameter $f=4(k+2)$. The first inequality of (8) suffices.
Mixed cap $k+1$ now forces $B(2^{4j})\le2^j(1+20j)^k$ for every $j$,
incompatible with cube-root growth even without the Sidon or
disjointness conditions. For $p+1\in[4,7]$, zero mixed cap already
fails for a singleton host. The Lean statement gives the upper bound
and the exclusions of budgets $k+1$ with $4(k+2)\le p+1$.
[`Envelope.linear_budget`](../Erdos749/EnvelopePrice.lean).

**Small check.** [`partner_probe.py`](partner_probe.py) recomputes
both potential increments from scratch after each addition on five
toy scales. A separate 16-point catalogue test places 206 templates
and compares global and within-block short-pair counts, then evaluates
all 65,536 response masks. The toy constants are not the constants in
(6). [Exact output](partner_probe.txt).

**Boundary for #749.** Theorem A does not give a single cap as
$g\to\infty$. Theorem B constructs an obstruction, not a feature
forced in every potential solution. In particular neither theorem
establishes or refutes positive lower density of a bounded-cap
self-sumset.
