# A sharp threshold for mixed representation obstructions

For sets of nonnegative integers let
$r_{D,B}(n)=|\{(d,b)\in D\times B:d+b=n\}|$ and $r_D=r_{D,D}$.
Caps count **ordered** pairs, diagonals included. Say $B$ is a
companion of $D$ at budget $b$ if $r_{D,B}\le b$ pointwise. Write
$B[u,H)=B\cap [u,u+H)$ for a window of **length** $H$.

**Theorem 1 (one host, all budgets).** There is a single $D$ with
$r_D\le 4$ such that for every integer $k\ge0$:

1. Every companion $B$ at budget $k+1$ satisfies, for all $u,s\ge0$,
   $$
     |B[u,2^s)|\le (1+5s)^k.                                         \tag{1}
   $$
2. There is a companion $B_k$ at that budget with $r_{B_k}\le 4^k$
   and $|B_k[0,2^{4s})|\ge\binom{s}{k}$ for every $s\ge0$.

Thus the logarithmic exponent in (1) is exact **for this same host**,
even if companions in the lower example must themselves have bounded
representations. There is no self-cap assumption in the upper bound.
[Lean: `sharp_bounded`](../Erdos749/TrapWordCap.lean).

**Theorem 2 (threshold).** For every $D$ with $r_D\le3$ there exists
a companion $B$ at budget two with $r_B\le2$ and
$$
      |B[0,64m^4)|\ge m\qquad (m=0,1,\ldots).                         \tag{2}
$$
In particular four is the smallest possible host cap in Theorem 1,
even for the upper bound alone at budget two.
[Lean: `below_four` and `threshold`](../Erdos749/TrapThreshold.lean).

**Relevance to #749.** If $\underline d(B+B)>0$, pair counting gives
$|B[0,X)|\gg\sqrt X$ for all large $X$. Consequently no such $B$ is
a bounded-budget companion of the host in Theorem 1. This includes
every bounded-self-cap superset of that host, by monotonicity. The
host is **not arbitrary**. The result rules out a universal extension
principle, not carefully coordinated constructions. A finite,
quantitative obstruction that can be installed after *any* given
finite prefix is proved in Section 4. For the distinction between
finite prefixes and infinite hosts see [GENERIC.md](GENERIC.md).

## 1. Reflections, orientations, and the number four

Call a set **rising** if every $x<y<z$ in it has $2y<x+z$, and
**falling** if every such triple has $2y>x+z$. At a fixed sum $n$
the two slices are reflections: a triple on one side appears reversed
on the other. Hence two rising sets have mixed cap two. In particular
a rising set has self cap two.

Let $R$ be a collection of reserved positive diameters. We want our
host to be rising except possibly on triples whose diameter is in $R$.
Call a finite falling set $T$ *clean* if every triple diameter is
outside $R$. **Pairs are not tested for cleanliness.** In particular,
every two-point set is a valid pattern. For any translate $V=n-T$,
$V$ is rising and clean. It has mixed cap two with any such host:
three solutions would give opposite orientations on an unreserved
diameter. [`oriented.mixed`](../Erdos749/TrapShape.lean).

Reserve the bands
$$
    R=\bigcup_{j\in J}[2^j,2^{j+1}),\qquad J=\{8,64,512,\ldots\}.
$$
Enumerate all the clean falling patterns. Starting with the empty set,
suppose the current finite host $F$ has self cap four and satisfies the
orientation condition. Choose $j\in J$ so large that $w=2^{j-1}$
exceeds every point of $F$ and $T$; place $V=n-T$ in $[3w,4w)$.
All gaps between $F$ and $V$ lie in $(2w,4w)$, hence in $R$. Every
new triple meeting both parts is exempt. Moreover
$$
     F+F\subset [0,2w),\quad F+V\subset[3w,5w),\quad
     V+V\subset[6w,8w).
$$
Only the middle range pays twice for a mixed sum, so its ordered cap
is $2\cdot2=4$. This proves the induction. In the increasing union
$D$ all caps and orientations persist, since violations are finite.
Every clean falling pattern now has a reflection in $D$.
[One step](../Erdos749/TrapMerge.lean) ·
[Infinite host](../Erdos749/TrapHost.lean).

If $r_{D,B}\le k+1$, every clean falling subset of $B$ therefore
has at most $k+1$ points. It remains to quantify that restriction.

## 2. Dyadic counting with exceptional bands

Take a nonempty finite subset $F$ of $B$ of diameter below $2^s$,
write $x=\min F$, and divide $F\setminus\{x\}$ into the bands
$$
    F_j=F\cap[x+2^j,x+2^{j+1}),\qquad 0\le j<s.
$$
If $j\notin J$, one can prepend $x$ to any clean falling subset of
$F_j$: for $y<z$ there, $z-x<2(y-x)$, and the diameter $z-x$ is
unreserved. Thus the maximum allowed length drops by one in this
band. If $j\in J$, keep the same allowance.
[`avoids.reduce`](../Erdos749/TrapBands.lean).

Let $W$ be nondecreasing and suppose
$$
   1+\sum_{j<s}\begin{cases} W(j)&j\in J,\\1&j\notin J\end{cases}
   \ \le W(s).                                                       \tag{3}
$$
By induction on $s$, if the allowed length is $k+1$, then
$|F|\le W(s)^k$. At $k=0$ every pair is tested. For $k\ge1$
the ordinary bands cost at most $W(s)^{k-1}$ each, and a reserved
band costs at most $W(s)^{k-1}W(j)$. Including $x$ gives (3).
[`local_bound`](../Erdos749/TrapWeight.lean).

Take $W(s)=1+s+2\sum_{j\in J,\ j<s} j$. At exceptional indices
$j$ the earlier geometric sum gives $W(j)\le1+2j$, proving (3).
For all $s$ the sum of exceptional indices below $s$ is at most
$2s$. This proves (1).
[Weights](../Erdos749/TrapSpecial.lean) ·
[Arbitrary windows](../Erdos749/TrapWindows.lean).

### Matching companions

Use the sparse words
$$
     B_k=\left\{4\sum_{i\in I}16^i: I\subset\mathbb N_0,\ |I|\le k\right\}.
$$
For $x<z$ in $B_k$ their highest different bit $i$ belongs to $z$,
and $3\cdot16^i<z-x<5\cdot16^i$. Thus $\lfloor\log_2(z-x)\rfloor$
is $1$ or $2$ modulo four and is never reserved. For any fixed
target sum, its $B_k$ slice is falling by the orientation of $D$.
If its last point is $z$, distances from earlier points to $z$
decrease by a factor strictly larger than two. They must use distinct
bits of $z$, so there are at most $k$ earlier points.

There are $\binom{s}{k}$ words of weight exactly $k$ supported in
the first $s$ positions, all below $16^s$. No carries occur in sums.
Fixing a sum fixes its support of at most $2k$ bits, so at most
$2^{2k}$ first summands are possible.
[Separation](../Erdos749/TrapWords.lean) ·
[Compatibility](../Erdos749/TrapSharp.lean) ·
[Self cap](../Erdos749/TrapWordCap.lean).

## 3. Below four: greed works

For $a<b$ call $n$ a common center if $n-a,n-b\in D$. Two common
centers $u<v$ give four entries
$$
     u-a,\qquad u-b,\qquad v-a,\qquad v-b
$$
paired by reflection at sum $u+v-a-b$. Unless $v-u=b-a$ these
are distinct, contradicting $r_D\le3$. Thus there are at most two
common centers. [`rigid`](../Erdos749/TrapCenters.lean).

Suppose we have chosen $m$ distinct companion points satisfying both
caps in Theorem 2. Seek one more $x<L^2$ with $L=8(m+1)^2$.
A new mixed triple uses two old points. For each of their at most
two common centers $n$, at most $3L$ choices of $x$ have $n-x\in D$:
the forbidden set is a reflected subset of $D$ inside an interval
of length $L^2$, so its squared cardinality is at most $6L^2$ by
pair counting. This costs at most $6m^2 L$ exclusions. Also exclude
existing points, solutions of $2x=a+b$ and solutions of $x+c=a+b$
for old $a,b,c$. In all,
$$
      6m^2L+m+m^2+m^3<L^2.
$$
The new point preserves both caps. Taking the increasing union of
the finite sets proves (2); the numerical positions chosen need not
be increasing. [Counting](../Erdos749/TrapConflicts.lean) ·
[Greedy step](../Erdos749/TrapGreedy.lean).

## 4. An effective finite forcing theorem

**Theorem 3.** Let $L\ge1$, $c\ge4$, $M=2^L$, $H=2^{65L}$ and
$P=2^{1024L^2}$. Every $F\subset [0,M)$ with $r_F\le c$ extends
to some $G\subset[0,P)$ with $G\cap[0,M)=F$ and $r_G\le c$ such that
for **all** $B\subseteq\mathbb N_0$ and all $u$,
$$
     |B[u,H)|>2^{11L}
     \ \Longrightarrow\
     \exists n\in[u+M,u+P):\quad r_{G,B}(n)> L+1.                     \tag{4}
$$
The threshold $c=4$ is exact even without prescribing a prefix: with
$c\le3$, use (2) at $m=2^{12L}$. Then $64m^4\le H$ and the mixed
cap is two. [Lean: `frozen` and `fast_threshold`](../Erdos749/TrapQuant.lean).

**Which patterns are needed?** Reserve all diameters outside $[M,H)$.
Consider any set of diameter less than $2^s M\le H$ avoiding clean
falling patterns of length $k+2$. Its size is at most
$$
     M\,16^k(17/16)^s.                                                \tag{5}
$$
Indeed, the first $M$ positions cost at most $M$, and the bands
$[x+2^j M,x+2^{j+1}M)$ for $j<s$ all allow prepending $x$. Induct
on $k$ and sum a geometric series, starting with size at most one
for $k=0$. Apply (5) with $s=64L$, $k=L$; since
$(17/16)^{64}<64$, the result is at most $2^{11L}$. Therefore a
response above the threshold contains a required pattern after
translation by $-u$. [`entropy` and `inevitable`](../Erdos749/TrapRate.lean).

**How to fit them all.** The sequential placement of Section 1 would
be too expensive. Make a list of all clean falling $T_i\subset[0,H)$
of size $L+2$. Let $C$ be one plus its length; then
$C\le1+H^{L+2}\le 2^{196 L^2}$. Assign $F$ index zero and use
$$
   a_i=i+2C i^2,\qquad
   G=F\cup\bigcup_{1\le i<C} \big((2H+1)a_i+H-T_i\big).
$$
The $a_i$ form a Sidon set: a sum gives $i+j$ modulo $2C$, hence
exactly, and then $i^2+j^2$, determining the unordered pair. Since
all small coordinates are in $[0,H]$, no carry reaches the address.
One unordered pair of blocks contributes to each sum. Within a new
block the cap is two. Between distinct new blocks the mixed cap is
two by orientation. Against $F$ it is also at most two: no triple
from $F$ has diameter $\ge M$, whereas every triple in a new block
does. Thus $r_G\le c$. Each address center $(2H+1)a_i+H$ lies in
$[M,P)$, and adding $u$ to the center of the required pattern gives
(4). [Address separation](../Erdos749/TrapWarehouse.lean) ·
[Size](../Erdos749/TrapAddresses.lean) ·
[Assembly](../Erdos749/TrapTiles.lean).

**Finite check.** [`trap_probe.py`](trap_probe.py) builds the
unrestricted falling-pattern family on $[0,16)$ up to translation.
The host has 323 points and ordered cap four. Over all 65,536 response
masks its mixed peak equals the longest falling subsequence, computed
independently by dynamic programming. Maximum sizes at mixed budgets
one through five are $1,5,11,15,16$. This small test does not estimate
the optimal constants in (4). [Output](trap_probe.txt).

## 5. The reach is of optimal order in the exponent

**Theorem 4.** For $L\ge3$, $4\le c\le L+1$, every test as in
Theorem 3 needs at least $2^{42L^2}$ different available target sums,
even if it only works at $u=0$. Consequently the least possible
reach is $2^{\Theta(L^2)}$. This is an optimal-order statement for
the *universal finite test at the stated response size*, not an
optimality claim for the divergence rate against sets of positive
lower sumset density. [Lean: `sharp_reach`](../Erdos749/TrapReach.lean).

Here is a general counting inequality. Suppose $1\le k\le m\le H$,
$r_D<k$, and a finite set $S$ of possible targets detects every
$m$-element subset $B$ of $[0,H)$, meaning that some $n\in S$
has $r_{D,B}(n)\ge k$. Then
$$
      \binom Hk\le |S|\binom{m-1}k\binom mk,\qquad
      k!\,(H+1-k)^k\le |S|((m-1)m)^k.                                \tag{6}
$$
In fact **no length-$H$ window of $D$ can have $m$ elements**.
Translate $m$ of them down by the window origin $u$. Any hit at $n$
would then give $k$ self-representations at $n+u$. Thus the slice
$(n-D)\cap[0,H)$ has at most $m-1$ elements. Each target detects at
most $\binom{m-1}k\binom{H-k}{m-k}$ possible responses, by choosing
$k$ hits and the remaining $m-k$ entries. Comparing with
$\binom Hm$ proves the first inequality; descending factorials give
the second. [Window argument](../Erdos749/TrapDetect.lean) ·
[Counting](../Erdos749/TrapCost.lean).

Now use $H=2^{65L}$, $m=2^{11L}+1$, $k=L+2$.
Since $(H+1-k)/((m-1)m)\ge2^{42L}$, (6) gives the claimed lower
bound. It applies even to infinite hosts and arbitrary nonconsecutive
choices of target sums. The construction in Theorem 3 works
simultaneously on all translates of the response window.
