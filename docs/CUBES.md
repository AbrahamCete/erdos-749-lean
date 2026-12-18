# Sharp growth under dilation reuse, and a product obstruction

**A matching rate.** Write $P_j=A\cap[0,2^j)$ and $r_A(s)$ for the
ordered sum count. There is one infinite **Sidon** set $A$ and a sequence
of distinct odd primes $x_i$ such that
$$
  P_{j+2}\subset\{1,2,x_j\}\cdot P_{j+1}\qquad(j\ge0),\qquad
  \log |P_{n+1}\setminus P_n|
     =\Theta\!\left(\frac{n\log\log n}{\log n}\right).
$$
The upper order holds even for arbitrary real dilations with a bounded
number of new points per step, **without** an additive hypothesis or
nestedness. In particular, bounded dilation reuse can give much more
than polylogarithmic size as a function of $N=2^n$, but not even
$N^\delta$ for any fixed $\delta>0$. Thus this method does not solve
Erdős #749.

**An obstruction with growing alphabets.** Even if the number of
multipliers is unbounded, a Cartesian product of $m$ nonsingleton
positive digit sets with a uniform ordered cap loses an exponential
factor in $m$ compared with square-root size. There is a version for
covers by adaptive (non-Cartesian) product trees. See Section 5 below.

The formal results are the finite inequalities below and the infinite
existence statements. Asymptotic notation is used here to explain the
rates, not as a substitute for kernel-checked inequalities.

## 1. Precise sharp estimates

Set $Z_j\subset\mathbb N$, finite. In a transition from $Z_j$ to
$Z_{j+1}$, suppose every element comes either from a real multiple of
an element of $Z_j$, or from an exceptional set, with the number of
multipliers plus the number of exceptions at most $R$. Both sets of
choices may vary at every step. If all $a\in Z_n$ satisfy $a\le2^u$,
$k\ge1$ and $2^{2^k}\le u$, then
$$
 |Z_n\setminus\{0\}|^{2^{k-1}}
 \le 2^{\,2ku+|Z_0|+nR}.                                      \tag{1}
$$
There is **no** size constraint on the intermediate levels.
For the Sidon example, for $k\ge4$ and $n\le2^{2^{k+1}}$,
$$
 |P_{n+1}\setminus P_n|
 \ge 2^{(k+11)\lfloor n/2^{k+12}\rfloor}.                       \tag{2}
$$
Take $Z_j=P_{j+1}$, $u=n+1$ and $2^{2^k}\le n\le2^{2^{k+1}}$.
Then $2^k\asymp\log n$ and $k\asymp\log\log n$, proving the stated
matching order on the logarithm. This is a fixed-three-map example;
there is no claim about the minimum possible menu size.

Lean: [`dilation_bound`](../Erdos749/DyadicMenu.lean),
[`fast_sidon`](../Erdos749/DyadicLower.lean) and
[`sharp_menu`](../Erdos749/DyadicSharp.lean)
in `Erdos749.Dyadic`.

## 2. Why (1) holds

Use the valuation vector $v(a)=(v_p(a))_p$ over $\mathbb Q$ for $a>0$
and put $v(0)=0$. Every multiplier creating at least one positive integer
from another is rational, and adds **one** vector to all its input
profiles. An exceptional point contributes at most one more vector.
The final profiles therefore lie in a space spanned by at most
$M=|Z_0|+nR$ vectors.

As in [the affine argument](AFFINE.md), restrict to at most $M$
coordinates separating these profiles. For $D\ge1$, give primes below
$2^D$ weight one and all others weight $D$. Every restricted code for
$1\le a\le2^u$ has weighted sum at most $u$, and distinct $a$ have
distinct codes. For $0<\rho<1$ their number $L$ thus satisfies
$$
 L\rho^u\le (1-\rho)^{-2^D}(1-\rho^D)^{-M}.
$$
Choose $\rho^D=1/(2D)$. Bernoulli's inequality twice gives
$1-D(1-\rho)\le1/(2D)$, hence $(1-\rho)^{-1}\le2D$, and
$(1-1/(2D))^D\ge1/2$. Consequently
$$
 L^D\le (2D)^{D2^D+u}2^M .
$$
Set $D=2^{k-1}$, so $D2^D\le2^{2D}\le u$. This proves (1), and more
generally a sharp-order bound for arbitrary sets of valuation rank
$O(u)$ and height $2^u$. No assumption on which primes occur in the
generators was made.
[`optimized` and `rank_height`](../Erdos749/DyadicBudget.lean).

## 3. A Sidon cube closed under doubling

We construct distinct odd primes $x_i\le(i+4096)^{512}$ such that
$$
 \mathcal B=\left\{2^a\prod_{i\in S}x_i:
        a\ge0,\ S\subset\mathbb N\text{ finite}\right\}
$$
is Sidon, meaning $b_0+b_1=b_2+b_3$ implies $b_0=b_2$ or $b_0=b_3$.
In particular $r_{\mathcal B}\le2$. The set in (2) is a subset of
$\mathcal B$, **not** the whole of it.
[`supply`](../Erdos749/DyadicSeries.lean).

### Disjoint pools

Put $w_i=4096(i+1)(i+2)$ and $Q_i=(i+4096)^8$.
Use primes of zero-based ranks in $[Q_i^{60},Q_i^{60}+Q_i^{59})$.
These bands are disjoint, and the elementary Chebyshev bound in
[`many_primes`](../Erdos749/PrimeSlots.lean)
gives $\pi(Q^{64})\ge Q^{61}$ for $Q\ge4096$. The pool $B_i$ therefore
has at least $w_i^{144}$ choices, each at most
$Q_i^{64}=(i+4096)^{512}\le w_i^{512}$. Choose independently from each
of finitely many pools; the estimate will be uniform in their number.

### Active columns and normalized exponent patterns

Suppose four terms give a nontrivial equality. A column records which
of the four products use $x_i$. Divide away all columns present in all
four products and the least power of two. Each active column now has a
nonempty proper pattern $g\subset\{0,1,2,3\}$. There must be an active
column: powers of two alone are Sidon, as the larger of the two
exponents on each side must coincide. Denote the normalized terms by
$2^{a_j}U_j$, with $\min a_j=0$, and write
$W=\prod_{i\text{ active}}w_i$. Then $W\ge4096$ and
$U_j\le W^{512}\le 2^{512W}$.

No nonempty proper group of the four signed terms can sum to zero.
A singleton cannot; a pair would be a matched pair across the equality;
three terms would leave a vanishing singleton. Put $K=512W$. A gap
from an exponent $b$ to the next exponent $\ge b+K+2$ would contradict
this property. Indeed, reducing modulo $2^{b+K+2}$ removes the upper
group and leaves both low sums strictly smaller than the modulus.
Thus the low sums would be equal. With four terms, every exponent is
at most $3(K+2)<W^2$, so at most $W^8$ profiles need be considered.
[`no_gap`](../Erdos749/DyadicGap.lean),
[`bounded_span`](../Erdos749/DyadicSpan.lean),
[`bounded_profile`](../Erdos749/DyadicReduce.lean).

### Counting forbidden assignments

Fix normalized membership and exponent patterns. Among the at most
16 groups of identical column patterns choose one with maximum product
of active weights, say $V$. Then $V^{16}\ge W$. This group is nonempty
and proper as a pattern of rows. Freeze the choices in all other groups.
Changing the product in this group by a ratio $r$ multiplies precisely
its indicated terms by $r$. If both assignments give a collision,
subtracting the equations gives $(r-1)$ times a nonvanishing proper
signed subsum. Hence $r=1$, and the disjoint prime pools determine
every remaining choice by unique factorization. The probability for
this pattern and exponent profile is at most $V^{-144}\le W^{-9}$.
[`slice_bound`](../Erdos749/DyadicFiber.lean).

After summing over exponents this leaves $W^{-1}$. A union bound over
nonempty support patterns costs at most
$$
 \prod_i (1+15/w_i)-1 < 1 ,
$$
since $\sum_i 15/w_i<\log2$. A common column was **removed**, not
counted as a second inactive choice. Thus a simultaneous finite choice
exists. The product of finite discrete pools is compact. The constraints
on the first $n$ indices, including all possible powers of two, are
closed, nested and nonempty. Intersecting them proves the infinite
claim. [`finite_selection`](../Erdos749/DyadicChoice.lean),
[`selection`](../Erdos749/DyadicCompact.lean).

A smaller preliminary variant omits the powers of two and uses pairs
of nearby prime pools. It yields the distinct statement
[`prime_series`](../Erdos749/PrimeSeries.lean)
with heights $(\lfloor i/2\rfloor+4096)^{64}$ and
[`affine_cascade`](../Erdos749/CubeReuse.lean)
with $2^n$ points by height $(n+4096)^{64n}$, using three dilations
and no doubling requirement. See [`cube_probe.py`](cube_probe.py)
and its [output](cube_probe.txt).

## 4. Scheduling the sharp lower example

Let $\mathcal S_n$ consist of the supports $S\subset[0,n)$ satisfying,
for each $i\in S$, the following activation rule: for some $m\le i$,
$$
        S\cap[0,i)\subset[0,m),\qquad 2^m x_i\le 2^{i+1}.
$$
These families increase with $n$. An induction removing the largest
index gives $U(S)=\prod_{i\in S}x_i\le2^n$ for $S\in\mathcal S_n$.
Let $A$ contain $2^a U(S)$ if $S\in\mathcal S_n$ for some $n$ with
$2^aU(S)\ge2^n$. This is a subset of $\mathcal B$.

Consider a point $u\in[2^{j+1},2^{j+2})$ with support $S\in\mathcal S_{j+1}$.
If $j\notin S$, the odd core is at most $2^j$ and $u/2$ was already
present. If $j\in S$, the activation rule implies $u/x_j\ge2^m$ and
$S\setminus\{j\}\in\mathcal S_m$, so $u/x_j$ was present. In either
case the old point lies below $2^{j+1}$. The identity retains all old
points. This proves the three-map property.
[`path_step`](../Erdos749/DyadicSchedule.lean).

Every $S\in\mathcal S_n$ contributes to shell $[2^n,2^{n+1})$ by
doubling its core as needed; its primes recover $S$. Suppose
$x_i\le 2^h$ for $i<n$. For $t+2h\le n$, adjoining **any one** index
in $[t+h,t+2h)$ to any $S\in\mathcal S_t$ gives an admissible support
at $t+2h$, and all the results are distinct. Hence
$|\mathcal S_n|\ge h^{\lfloor n/(2h)\rfloor}$. For the parameters of
(2) we may take $h=2^{k+11}$, proving (2).
[`block_count`](../Erdos749/DyadicGrowth.lean).

## 5. Adaptive product trees lose exponentially

Let $F$ have size $d\ge2$ and $r_F\le C$. Consider a depth-$m$ tree of
height $H$:

- A leaf is any set in $[0,H]$ with cap $C$.
- An internal node has a label set $D\subset[0,U]$ with cap $C$ and
  $U\ge2$. Each $x\in D$ has its own child set $G_x$ covered by a
  tree of height $H_x$ one level shallower, with $UH_x\le H$. Its
  output may use any subset of the values $f_x(y)$ for $y\in G_x$,
  where $0\le f_x(y)\le xy$. The child trees, functions, and alphabets
  may all depend on the path.

If $R$ trees cover $F$, then
$$
  4^m(d^2)^{8C+1}\le R^2\,3^m(24C)^{8C} H^{8C+1}.              \tag{3}
$$
Thus at $d\ge c\sqrt H$ the number of trees is at least
$c^{8C+1}(24C)^{-4C}(4/3)^{m/2}$. The height budgets matter:
the statement does not apply to a description with arbitrary
translations or arbitrary added digits.
[`tree_loss`](../Erdos749/ProductCover.lean) in
`Erdos749.Multiplicative`.

For $F=\{\prod_i x_i:x_i\in D_i\}$ with $m$ finite nonsingleton
**positive** integer alphabets and $H=\prod_i\max D_i$, (3) holds
with $R=1$ from the output cap alone. Indeed, fixing all other digits
exhibits a positive dilation of each $D_i$ inside $F$, so its cap is
inherited. Unique encoding is **unnecessary**. A subset version holds
when caps on the digits are assumed separately.
[`product_loss`](../Erdos749/ProductLoss.lean),
[`tensor_loss`](../Erdos749/ProductTensor.lean).

**Proof.** Write $S_q(D)=\sum_{x\in D}x^q$, $q=4C$. On the output
set, $d^3\le24C\,S_1(F)$: at least $d/2$ points lie below or at twice
the mean, and their pair sums number at most $4S_1(F)/d+1\le
6S_1(F)/d$. Jensen then gives $d^{2q+1}\le(24C)^q S_q(F)$.
[`weight_bound`](../Erdos749/ProductMoment.lean),
[`power_lower`](../Erdos749/ProductPowers.lean).

For an alphabet $D$ of height $U$, apply $(4xy)^q\le(x+y)^{2q}$.
The final fiber at $2U$ has at most one ordered pair, not $C$.
Using $\sum_{n<T}n^{2q}\le T^{2q+1}/(2q+1)$ gives
$$
 S_q(D)^2\le U^{2q}\left(1+\frac{2CU}{2q+1}\right)
              \le \frac34 U^{2q+1}\quad(U\ge2).
$$
A leaf of height $0$ or $1$ satisfies $S_q(D)^2\le U^{2q+1}$ directly.
At a node the power sum is at most $S_q(D)\max_x S_q(G_x)$.
Iterate, sum over the $R$ trees and combine with the lower bound.
This proves (3). [`power_bound`](../Erdos749/ProductBound.lean),
[`Tree.power_save`](../Erdos749/ProductTrees.lean).

## 6. Exact computational illustration

[`dyadic_probe.py`](dyadic_probe.py) greedily finds five primes
$101,167,521,929,1879$ whose 32 squarefree products are Sidon even
after **all** dyadic dilations. For odd cores of at most $B$ bits,
normalize a pair by its smaller exponent. Its sum has odd part
$\operatorname{odd}(x+y)$ for a zero gap, or $x+2^h y$ for $h>0$.
Two templates collide after free doubling exactly if their odd parts
agree. If both gaps exceed $B$, reduction modulo $2^B$ recovers $x$,
then oddness recovers $h,y$. If one gap is at most $B$, the other is
at most $2B+1$ by size. The finite check therefore covers all powers.
A sparse activation schedule checks all 46 transitions and all unordered
sums in a 351-point prefix. [Output](dyadic_probe.txt). The numerical
examples are not used in the infinite existence proof.
