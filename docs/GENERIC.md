# Arbitrary finite histories versus generic infinite histories

**Two different quantifiers.** For a generic bounded-representation
set $D$ of ordered cap at least four, *every* set $B$ with
$\underline d(B+B)>0$ has large mixed peaks against $D$. Nevertheless,
if even one such $B$ with bounded self cap exists, its lower density
can be matched after **every prescribed finite prefix** within any
sufficiently large fixed self cap. These two statements are compatible.
They identify why neither a finite extension argument with no control
of the delay nor a generic obstruction settles #749.

Here $r_{D,B}$ counts ordered sums, $r_D=r_{D,D}$,
$A(X)=|A\cap[0,X)|$, and
$$
     \mathcal X_c=\{D\subseteq\mathbb N_0:r_D\le c\}.
$$
Use the product topology on indicator functions. A cylinder fixes both
the ones and the zeros below some cutoff. Generic means *residual*:
the conclusion holds outside a countable union of nowhere dense sets.
It has no probability interpretation here.

## 1. One exceptional set for all companions

**Theorem A.** Fix an integer $c\ge4$ and any function
$\phi:\mathbb N_0\to\mathbb N_0$. For a residual set of $D\in\mathcal X_c$
all the following hold.

* For arbitrarily large $X$, $(D+D)(X)\ge X/8$.
* For **every** $B$ with $\underline d(B+B)>0$, there are arbitrarily
  large $n$ such that
  $$
           r_{D,B}(n)>\frac{\sqrt{\log_2 n}}{32}.                     \tag{1}
  $$
  No self cap on $B$ is assumed.
* For arbitrarily large $M$, simultaneously for $M\le s\le M+\phi(M)$,
  **all** $u,k\ge0$, and **all** sets $B$ with $r_{D,B}\le k+1$,
  $$
           |B\cap[u,u+2^s)|\le (2s)^k.                               \tag{2}
  $$

In particular the set of $D$ admitting *any* companion of bounded
mixed cap with positive lower sumset density is meagre. Taking $B=D$
shows $\underline d(D+D)=0$ generically; taking $B\supseteq D$
shows that generically no bounded-representation superset can repair
this. $\phi$ is fixed **before** choosing the residual set.
[Lean: `generic_test`, `meagre`, `at_four`](../Erdos749/TrapBaire.lean).
The formal version of (1) is $n<2^{1024r_{D,B}(n)^2}$.

**Proof.** The space is compact and nonempty: a violation at any
target $n$ depends on only the first $n+1$ coordinates. For each
integer $j$ consider a requirement that $D$ contain some finite
$G$ with a specified property depending on $j$. Its realization is
open, even when the property itself has universal quantifiers. To
prove density, it suffices to extend every legal finite prefix
$F\subset [0,N)$, without changing its zeros, to such a finite
$G\in\mathcal X_c$. Intersect over $j$ and use the Baire theorem.
[`Space` and `generic`](../Erdos749/TrapGeneric.lean).

1. **High points.** Choose a prime $p>N+j+7$ and adjoin
   $V=\{2N+2pt+(at^2\bmod p):0\le t<p\}$, $a\ne0\bmod p$.
   This parabola has self cap two: a sum gives $t+u$ exactly,
   and $a(t^2+u^2)$ modulo $p$ determines $tu$ modulo $p$. Distinct
   rows are more than $p$ apart, so $r_{F,V}\le1$. The old-old sums
   lie below $2N$, and the other sums have total cap at most
   $2+2\cdot1=4$. The $p(p+1)/2$ unordered sums of $V$ lie below
   $X=4p^2+4N$, giving the first assertion. [`scatter_cross`](../Erdos749/TrapParabola.lean).
2. **Large mixed values.** Use [Theorem 3 of TRAPS.md](TRAPS.md)
   with $L\ge j$ large enough that $2^L\ge N$. This installs a finite
   test, preserved in every larger set, so that whenever
   $B(2^{65L})>2^{11L}$ some $n\in[2^L,2^{1024L^2})$ has
   $r_{D,B}(n)>L+1$. Generic $D$ pass such tests for arbitrarily
   large $L$. If $\underline d(B+B)>0$, then
   $B(X)^2\ge(B+B)(X)\gg X$ eventually. Thus (1) follows. We
   intersect only **countably many** requirements; the quantifier over
   $B$ lies *inside* the finite test. [`generic_push`](../Erdos749/TrapFilters.lean) ·
   [`rich` and `signal_of_push`](../Erdos749/TrapRich.lean).
3. **Long sparse ranges.** Take $M\ge\max(N,j,1)$, $H=M2^{M+\phi(M)}$,
   and reserve all triple diameters outside $[M,H)$. Any $F$ as
   above satisfies the orientation condition vacuously. Insert a
   reflection of every clean falling template in $[0,H)$ by the
   separated construction of [TRAPS.md](TRAPS.md); the placements
   can be arbitrarily far away. Every companion at budget $k+1$
   now avoids clean falling subsets of size $k+2$ on any translate
   of this interval. In a window of length $M2^s$ the count is at
   most $(M+s)^k$: the base $k=0$ costs one point, and the next
   step costs $M$ initial positions and $s$ dyadic bands at the
   preceding exponent. This is at most $(2s)^k$ when $s\ge M$,
   proving (2) also on the shorter windows stated there.
   [`plateau`](../Erdos749/TrapPlateau.lean) ·
   [`wall.local_bound`](../Erdos749/TrapChain.lean).

**Near-full peaks are compatible with this obstruction.** Fix
$h\ge1$ and $\varepsilon>0$. With
$c=144(64\lceil372/\varepsilon\rceil+20)(2h+4)+48$ the first
requirement can be strengthened to
$$
   \exists\text{ arbitrarily large } X,\quad
   \forall\, 0\le i<h,\qquad
   (D+D)(X\lfloor\log\log X\rfloor^i)
     \ge(1-\varepsilon)X\lfloor\log\log X\rfloor^i.
$$
This uses the [finite cluster extension](CONSTRUCTIONS.md) in place
of the parabola. The same $D$ has (1), (2) and lower sumset density
zero. This is a fixed number of endpoints, **not** a uniform cap as
$h\to\infty$.
[`generic_clusters`](../Erdos749/TrapFilters.lean) ·
[`simultaneous`](../Erdos749/TrapRich.lean).

## 2. Completion with no loss in lower density

**Theorem B.** Suppose $r_A\le k$. For any $c\ge144k+48$, $N\ge0$
and $F\subset [0,N)$ with $r_F\le c$, there exists $B$ satisfying
$$
    B\cap[0,N)=F,\qquad r_B\le c,\qquad
    \underline d(B+B)\ge\underline d(A+A).                           \tag{3}
$$
In particular the cap does not depend on $N$, and a prefix already
saturating it is allowed. [Lean: `complete_prefix`](../Erdos749/TrapCompletion.lean).

**Proof.** Take a prime $p\ge N+8$, $q=2p^2$, and the [Bhalla
digit](CONSTRUCTIONS.md) $V\subset[0,q)$ with ordered self cap 72,
at most six points per row of length $2p$, and $V+V$ covering every
residue modulo $q$. Put
$$
      B=F\cup\{q(a+1)+v:a\in A,\ v\in V\}.
$$
Old-old sums are separated. A new-new sum has at most two choices
of low carry and hence at most $144k$ presentations. Against $F$
the low coordinate of a possible new point lies on a cyclic interval
of length at most $p$; the formal bound is 24 mixed choices, so the
two orders add at most 48. [`extend_cap`](../Erdos749/TrapTail.lean).

Modular coverage does **not** say $[0,q)\subseteq V+V$. For each
$r<q$ fix $v(r)\in\{r,q+r\}\cap(V+V)$. The map
$$
        (i,r)\longmapsto q(i+2)+v(r),\qquad
        i\in A+A,\quad i<\lfloor X/q\rfloor,\quad r<q
$$
is injective: the residue determines $r$ and then the quotient
determines $i$. It lands in $(B+B)\cap[0,X+3q)$. Thus
$$
       (B+B)(X)\ge q(A+A)(\lfloor X/q\rfloor)-3q .
$$
Taking the lower limit with $q$ fixed proves (3).
[`transfer`](../Erdos749/TrapWrap.lean).

## 3. An exact dichotomy, not a disproof

For $d>0$ define $\mathcal G_c(d)=\{A\in\mathcal X_c:
\underline d(A+A)\ge d\}$. Then exactly one of the following occurs:

* $\mathcal G_c(d)$ is empty for every $c$;
* for all sufficiently large $c$, $\mathcal G_c(d)$ is **dense and
  meagre** in $\mathcal X_c$.

Indeed, given a single element at any cap, (3) gives density at all
sufficiently large caps, and Theorem A gives meagreness. Conversely
a dense subset of the nonempty space is nonempty. The positive
answer to #749 is equivalent to the second alternative for all
$d=1-\varepsilon$, $0<\varepsilon<1$.
[`empty_or_dense`, `dense_iff`, `frozen_iff`](../Erdos749/TrapDichotomy.lean).

The distinction matters: a fixed infinite $D$ in Theorem A has
infinitely many installed tests. Extending an arbitrary **finite**
prefix in (3) can start paying its density guarantee only much later.
A dense meagre set is perfectly possible, so the topological result
cannot decide which alternative holds.
