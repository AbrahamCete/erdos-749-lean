# The worst mixed convolution between two near-full stages

**Sharp order, not a resolution of Erdős #749.** A prescription to
handle *every* possible old stage has an intrinsic cost. If the two
prefixes have lengths $P^2$ and $(LP)^2$, then in the minimax problem
below the mixed cost has order
$$
 \boxed{\quad \Phi(P,L)=\frac{\log(LP)}{\log(L\log P)}.\quad}
$$
This holds uniformly in the integer enlargement $L$, including when
the new points must extend the old prefix **without changing it**.
The self cap of the hostile stage is allowed to be of order $\Phi$.
This last qualification is essential.

## 1. Quantifiers and consequences

For finite sets of nonnegative integers write
$r_{D,F}(n)=|\{(d,f)\in D\times F:d+f=n\}|$ and $r_D=r_{D,D}$.
A stage at length $M$, accuracy $K\ge8$ and cap $C$ means
$$
  D\subset[0,M),\qquad
  K^2|[0,M)\setminus(D+D)|\le23M,\qquad
  r_D(n)\le C\quad\text{for all }n .
$$
Thus any fixed desired error is available by fixing $K$. Write
$V=(2K)^2$, $A=81920V$, $L_0=4(2V+1)$ and
$a=256+4K+A+(2A)^2(2K)^4$. These large constants are for clean,
fully explicit inequalities, not optimization.

**Frozen-prefix theorem.** Fix $K\ge8$. For every sufficiently large
integer $P$ and **every integer $L\ge L_0$**, there is a positive integer
$k$ with
$$
 \Phi/68\le k\le a\Phi .
$$
Put $M=P^2$, $N=(LP)^2$ and use the **same cap** $C=Ak$ at both stages.

* For **every** stage $D$ at $M$ there is a stage $G$ at $N$ with
  $G\cap[0,M)=D$ and $\|r_{D,G\setminus D}\|_\infty\le4096Vk$.
* There is a stage $D$ at $M$ such that **every** stage $G$ at $N$
  has $\|r_{D,G\setminus D}\|_\infty\ge k/a$. This lower bound does
  not even require $G$ to preserve $D$.

In particular the least mixed cap sufficient for a universal extension
at this chosen self cap is $\Theta_K(\Phi)$. Both the upper guarantee
and the adversarial example are nonvacuous. The old stage in the lower
bound is chosen **before** the new one; no independence is assumed.
See [`sharp_fresh`](../Erdos749/MixedUniform.lean).

**Two independent stages.** For every $L\ge1$ the same conclusion
holds for the cost $\|r_{D,F}\|_\infty$ with $F$ a stage at $N$ and
no nesting constraint. Here the upper bound works even for arbitrary
$D$ with $|D|^2\le2AkP^2$, **without any span or self-representation
restriction**. This includes every old stage by counting ordered pairs.
See [`sharp_order`](../Erdos749/MixedMinimax.lean).

The assertions are about the cap $Ak$ specified above, not every cap
comparable to it. Nor do they say that a fixed small cap forces the
same lower bound as $P\to\infty$.

### A direct obstruction to arbitrary-history interval lemmas

Put $R=\log P/\log\log P$. For **any fixed positive integer $C$**,
at every sufficiently large $P$ there exists $D\subset[0,P^2)$ with
$$
 |D|\le P,\qquad |D|R^2\le65536P,\qquad \max r_D\le36R
$$
such that **every** $F\subset[0,CP^2)$ with
$C|F|\ge P$ and $(\max r_F)^{32}\le P$ has
$\max r_{D,F}\ge R/128$. In particular this holds if $F+F$ has at
least $P^2$ elements and $r_F$ is bounded by any fixed constant, with
the starting threshold for $P$ allowed to depend on that constant.
See [`arbitrary_old` and `arbitrary_interval`](../Erdos749/MixedArbitrary.lean).

For comparison with the interval lemma in the manuscript cited in
Section 4, take $P=p^{16}$ for a prime $p$, and $C$ its fixed upper
span multiplier. An interval of length at least $p^{32}$ forces the
required number of distinct sums. This rules out a little-$o$ mixed
bound **uniform in the old set** in that formulation. It says nothing
about old sets selected by a specific recurrence.

### More informative unrounded statements

Take integers $k\ge a$ and $u\ge1$ satisfying
$$
   4(ku)^{20k}\le P\le(ku)^{64k}.
   \tag{1}
$$
For $u^2\le L\le4u^2$, we have $4k\le\Phi(P,L)\le68k$.
Then the lower mixed cost is **at least $k$**, not $k/a$.
In fact there is one stage $D$ with $|D|\le(2V+1)P$ that has both
of these properties:

1. For **all** $1\le L\le4u^2$ and **all** $F\subset[0,(LP)^2)$ with
   $|F|\ge\lfloor LP/k^{10}\rfloor$ and $\max r_F\le(ku)^{2k}$, one
   has $\max r_{D,F}\ge k$. No density hypothesis on $F+F$ is needed.
2. For **all** $L_0\le L\le4u^2$ and every stage $G$ of length $(LP)^2$
   even with the much larger cap $(ku)^{2k}$, one has
   $\max r_{D,G\setminus D}\ge k$.

For the upper guarantee with frozen prefix, $2K\le L$ suffices as long
as $u^2\le L\le4u^2$. The proofs are
[`hard_stage`](../Erdos749/MixedGame.lean),
[`hostile_prefix` and `extend`](../Erdos749/MixedFresh.lean),
and [`calibrated.fresh`](../Erdos749/MixedThreshold.lean).

Two slices illustrate the meaning of the order estimate:

* **Comparable scales.** At $L=1$ the cost is
  $\Theta_K(\log P/\log\log P)$ at **every sufficiently large $P$**.
  The lower bound allows response cap $k^{2k}\ge P^{1/32}$ and size
  only $\lfloor P/k^{10}\rfloor$. See
  [`equal_span`](../Erdos749/MixedPower.lean).
  Any fixed $L\ge L_0$ has the same order with frozen prefix.
* **Polynomial gaps.** Fix $k\ge a$, take any $u\ge4k$ and set
  $P=u^{40k}$, $L=u^2$. Now
  $N^{20k}=M^{20k+1}$ **exactly**. For this fixed gap exponent all
  caps are independent of $u$. Arbitrarily large near-full stages
  can force mixed cost at least $k$ against every near-full extension,
  and $4096Vk$ always suffices. Thus the dependence on the reciprocal
  of the exponent increment is linear in this worst-history problem.
  The same hostile prefix obstructs all intermediate $L'\in[L_0,L]$.
  See [`power_fresh`](../Erdos749/MixedThreshold.lean).

## 2. A finite adversarial test

The probabilistic ingredient is purely finite. Use positive integers
$m_0,k,s,q$ and nonnegative $m,b$, with $m_0\le2^m$. Write
$E(F)=\sum_d |\{(x,y)\in F^2:x-y=d\}|^2=\sum_n r_F(n)^2$.
For $B\ge0$ put
$$
 W=k^3q+B(1+kq/s)^k.
$$
Assume
$$
 4W(mks+2)\le m_0,\qquad
 16m_0(2m_0 k^2)^b\le q^{2b}. \tag{2}
$$
Then there is $D_0\subset[0,2m_0)$ such that
$$
 q|D_0|\le8m_0 k,\qquad \max r_{D_0}\le2b,
$$
and for **every** $F\subset[0,m_0)$ of size $ks$ with
$E(F)\le B|F|^2$, some $n\in[m_0,2m_0)$ has $r_{D_0,F}(n)\ge k$.
This is [`Mixed.choice`](../Erdos749/MixedChoice.lean).
Its formal variable `M` denotes $m_0$, **not** the final old endpoint.

### Random rows and their overlaps

Choose $k$ independent rows of $2m_0$ independent uniform symbols from
$\{0,\ldots,q-1\}$. A cell is active if its symbol is zero. Let $D_0$
be the set of positions active in at least one row. For fixed $F$,
partition it into $k$ blocks $F_i$ of size $s$. For each
$n\in[m_0,2m_0)$ and each word $(x_i)\in\prod_i F_i$, use the event
that the $k$ cells $(i,n-x_i)$ are active. A hit gives $k$ different
representations: the $x_i$ belong to disjoint blocks.

Write $\mu=m_0 s^k q^{-k}$ for the expected number of hits. Let
$\Delta$ be the sum of joint probabilities over **ordered pairs**
of events sharing at least one cell, including the diagonal.
If two words at targets $n,n'$ coincide in $\ell$ cells, their
joint probability is $q^{-2k+\ell}$. Use
$\mathbf1_{\ell>0}q^\ell\le(1+q)^\ell-1$ and expand over rows.
For $d=n-n'$ a matched row requires $x_i-x_i'=d$, hence has at most
$U(d)=|\{(x,y)\in F^2:x-y=d\}|$ possible pairs. Summing over the words,
the contribution at these two targets is at most
$$
 q^{-2k}s^{2k}\big[(1+qU(d)/s^2)^k-1\big].
$$
Put $x=U(d)/(ks)\le1$ and $c=kq/s$. Separating the linear term in
the binomial expansion gives
$$
  (1+cx)^k-1\le kcx+(1+c)^k x^2 .
$$
Each displacement occurs for at most $m_0$ ordered target pairs.
Since $\sum U=|F|^2$ and $\sum U^2=E(F)$, this proves
$$
 \boxed{\ \Delta/\mu^2\le W/m_0.\ } \tag{3}
$$
See [`MaskCollision`](../Erdos749/MaskCollision.lean),
[`MaskBudget`](../Erdos749/MaskBudget.lean),
[`MixedEnergy`](../Erdos749/MixedEnergy.lean)
and [`MixedChart`](../Erdos749/MixedChart.lean).

### Why the exponential tail is valid

We need a [Janson-type inequality](https://encyclopediaofmath.org/wiki/Janson_inequality),
not just the second moment bound. The following proof uses a finite
uniform average; it is included in Lean rather than imported as an
external assumption.

Let $I_j$ be the indicator that all cells of a nonempty specified
set $A_j$ are active. For $0\le z\le1$ write
$V_S=\prod_{j\in S}(1-zI_j)$. For $i\notin S$ split $S$ into the
neighbors $T$ of $i$ (intersecting cell sets) and nonneighbors $R$.
Then
$$
 \mathbb E I_i V_S \ge
 \mathbb E I_i V_R-z\sum_{j\in T}\mathbb E I_i I_j V_R .
$$
The first term is $p_i\mathbb E V_R$, $p_i=\mathbb E I_i$.
Forcing the cells of $A_i\cup A_j$ active cannot increase $V_R$, so
$\mathbb E I_i I_j V_R\le p_{ij}\mathbb E V_R$ for
$p_{ij}=\mathbb E I_iI_j$. Consequently
$$
 \mathbb E I_i V_S\ge
 \left(p_i-z\sum_{j:A_j\cap A_i\ne\varnothing} p_{ij}\right)
 \mathbb E V_S .
$$
For a nonnegative parenthesis use $V_R\ge V_S$; otherwise the claim is
automatic. Insert the $i$th factor, use $1+x\le e^x$, and iterate.
The probability of no hits is at most
$\mathbb E V_{\rm all}\le\exp(-z\mu+z^2\Delta)$.
The diagonal gives $\Delta\ge\mu$, so $z=\mu/(2\Delta)$ is allowed,
and the bound becomes $\exp(-\mu^2/(4\Delta))$. This proof permits
repeated events and uses no independence assertion for neighbors.
See [`MaskCost`](../Erdos749/MaskCost.lean)
and [`MaskAvoid`](../Erdos749/MaskAvoid.lean).

### Paying simultaneously for all responses and for the history

By (3), a union bound over at most $m_0^{ks}$ responses costs at most
$m_0^{ks}\exp(-m_0/(4W))\le1/4$. For any $j$ distinct positions, the
probability all belong to $D_0$ is at most $(k/q)^j$ by choosing a
witness row for each. If $r_{D_0}(n)>2b$, at most one representation
is diagonal, so there are at least $b$ disjoint unordered off-diagonal
pairs. Their smaller endpoints and $n$ determine all $2b$ positions.
The failure probability is at most
$$
 4m_0(2m_0)^b(k/q)^{2b}\le1/4 .
$$
Finally $\mathbb E|D_0|\le2m_0k/q$. The expected sum of the two bad
event indicators and $q|D_0|/(8m_0k)$ is at most $3/4$. An outcome
of cost below one proves the test. See
[`MixedFailure`](../Erdos749/MixedFailure.lean),
[`MixedCover`](../Erdos749/MixedCover.lean)
and [`MixedSelf`](../Erdos749/MixedSelf.lean).

**Passage to longer responses.** If $\max r_F\le B$ then *every*
subset $U$ has $E(U)\le B|U|^2$. If
$F\subset[0,Jm_0)$ and $|F|\ge Jks$, one of the $J$ windows contains
$ks$ elements. Translate them into the first window, apply the test,
and translate back. The target moves but the multiplicity persists.
This is why the lower bound is not confined to sums lying in the old
prefix. See [`MixedWindow`](../Erdos749/MixedWindow.lean).

## 3. Scale choices and the two-sided proof

### Making a small hostile set

Assume (1) with $k\ge256$. Define
$$
 v=k^{12}u^2,\quad s=\lfloor P/(4v)\rfloor+1,\quad p=vs,
 \quad m_0=p^2,\quad m=128k^2u,
$$
$$
 q=k^3up,\quad b=72k,\quad B=(ku)^{2k}.
$$
Here $p$ need **not** be prime. We have
$P\le4p$, $2p\le P$, $(ku)^{20k}\le p\le(ku)^{64k}$ and $m_0\le2^m$.
Since $1+kq/s=1+k^{16}u^3\le(ku)^{17}$, we have
$W\le2k^6up$. Substitution bounds the first cost in (2) by
$1040 k^9u^2ps\le p^2$.
For the second, $16p^2\le((ku)^2)^b$ and
$(ku)^2(2p^2k^2)\le q^2$. Thus the finite test yields
$$
  D_0\subset[0,P^2),\qquad k^2u|D_0|\le4P,\qquad
  \max r_{D_0}\le144k .
$$
Use $J=16L^2$. For $L\le4u^2$,
$(LP)^2\le Jm_0$ and $Jks\le\lfloor LP/k^{10}\rfloor$.
This proves the hard-response assertion already for $D_0$, simultaneously
for the whole range of $L$. See
[`MixedScale`](../Erdos749/MixedScale.lean),
[`MixedNumbers`](../Erdos749/MixedNumbers.lean)
and [`MixedLower`](../Erdos749/MixedLower.lean).

### A packet at an exact endpoint, even for an unbounded-span history

Let $X\ge4K$ be the desired new side length. For $k\ge a$ assume
$$
 X\le(ku)^{68k}, \qquad |D|^2u^2\le2AkX^2. \tag{4}
$$
Choose a prime $p'$ with $Kp'\le X\le 2Kp'$ by Bertrand's postulate.
Write $Q=(p')^2$ and let $D'$ be the image of $D$ modulo $Q$.
For $S\subset[0,Q)$, projecting a representation of $n$ as $d+s$
gives a representation of $n\bmod Q$ or $(n\bmod Q)+Q$ in $D'+S$.
At fixed $n$ this map is injective because $s$ determines $d$.
Hence folding costs a factor of at most two.

Set $h=1024k$, $d=|D'|$. From (4) and $k\ge(2A)^2(2K)^4$,
$d^4u^4\le k^3(p')^4$. Thus $d^hu^h\le k^{768k}(p')^h$.
The last $1023k$ factors of $h!$ give $h!\ge k^{1023k}$ and
$$
 4(p')^2 k^{768k}<h!\,u^h .
$$
Consequently $4(p')^2\binom d h<(p')^h$, exactly the hypothesis of
[`graph_selection`](../Erdos749/GraphSelection.lean).
The graph $S$ has $p'$ points, self cap $2h$, support at least $Q/6$,
and mixed cap $<h$ against $D'$, hence at most $2h$ against $D$.

Use the [greedy shift construction](CONSTRUCTIONS.md) with $V$ layers,
each containing two translates of $S$. Retain only points below $X^2$.
No sum below $X^2$ is lost. The resulting set $F$ satisfies
$$
 |F|\le2VX,\quad K^2H_F(X^2)\le23X^2,\quad
 \max r_F\le64hV,\quad \max r_{D,F}\le4hV,\quad
 Va\ge2X^2\quad(a\in F).
$$
Indeed $(V+6)Q\ge X^2$ and the layer construction has at most $23Q$
holes there. For mixed counts we simply sum the $2V$ translate bounds.
See [`MixedFold`](../Erdos749/MixedFold.lean),
[`MixedFactorial`](../Erdos749/MixedFactorial.lean)
and [`MixedUpper`](../Erdos749/MixedUpper.lean).

### Putting the two halves together

* Apply (4) at $X=P$ to $D_0$. Enlarge it by the resulting packet.
  The new $D$ has size at most $(2V+1)P$ and cap at most
  $144k+2(4hV)+64hV\le Ak$. It is a stage and still contains
  $D_0$, so no mixed lower bound is lost.
* For every stage $G$ at $(LP)^2$ we have $|G|\ge LP/2$ by counting
  sums. When $L\ge L_0$, the preceding size bound gives
  $|G\setminus D|\ge LP/4$, more than enough for the lower test.
* Conversely take any history with $|D|^2\le2AkP^2$ and $X=LP$.
  If $u^2\le L\le4u^2$, (4) holds. For an old stage $D$ and $L\ge2K$,
  every point of the resulting $F$ is at least $2P^2$.
  Thus sums using a fresh point are disjoint from all old-old sums.
  The union $G=D\cup F$ has cap at most
  $\max(Ak,64hV+2(4hV))=Ak$ and keeps the prefix exactly.

### Removing calibration

Set $u=\lfloor\sqrt L\rfloor$. For $P\ge4a^{20a}$ take the largest
$k\ge a$ with $4(ku)^{20k}\le P$ if one exists. Failure at $k+1$
implies $P\le(ku)^{64k}$. In (1) we have
$$
 20k\log(ku)\le\log P\le64k\log(ku),\quad
 ku\le L\log P\le(ku)^5,\quad LP\le(ku)^{68k}.
$$
These imply $4k\le\Phi\le68k$.
If no such $k$ exists, put $k=a$. We still have
$4k^{20k}\le P\le(ku)^{64k}$, enough for (4) and $1\le\Phi\le68k$.
Here the lower bound $k/a=1$ just uses a nonempty old stage and a
nonempty response (or fresh difference). A small old stage exists by
applying (4) with empty history. This case is **not** an assertion
of a nontrivial growing lower bound at arbitrarily large gaps.
See [`MixedOrder`](../Erdos749/MixedOrder.lean)
and [`MixedMinimax`](../Erdos749/MixedMinimax.lean).

For the arbitrary-history interval statement, use (1) with $u=C$
and $k\ge256+C$ and take $D=D_0$ *before* enlargement. Then
$4k\le R\le128k$ by $k\le\log P$ and
$P\le(kC)^{64k}\le k^{128k}$. Since $C^2\le k^{10}$, the required
size dominates $\lfloor CP/k^{10}\rfloor$; the span is contained in
$[0,(CP)^2)$, and $P\le((kC)^{2k})^{32}$. Apply the small hostile
set construction with $L=C$. The constants follow from
$|D|k^2\le4P$ and $\max r_D\le144k$.

## 4. What the obstruction does and does not settle

The [Hexagon manuscript 2612.00888v1, Proposition 5.3](https://hexagonmath.org/pdf/2612.00888v1)
gives an important comparison: it controls mixed sums against an
arbitrary old set at logarithmic-over-logarithmic scale in an interval
construction, with a different and stronger self-count guarantee.
The new point claimed for investigation here is the **adversarial
lower bound and its uniform gap dependence**, including near-full
histories and the frozen-prefix comparison. The proof does not rely
on that manuscript. No assertion of exhaustive priority is intended.

The obstacle concerns universal extension from arbitrary histories of
the stated quality. A construction can choose its own history, and
$k$ grows without bound for fixed $L$ as $P$ increases. A hostile
history at a growing cap is not a history that every fixed-cap
construction has to encounter. In particular these results do not
prove that a bounded-representation set must have zero lower density.

For small independent checks see [`mixed_probe.py`](mixed_probe.py)
and its [output](mixed_probe.txt). The search samples old sets, then
enumerates **all** eligible responses for each reported example. The
mask checks exhaust the indicated small product spaces. The large
integer checks test (2) and the calibration inequalities without
floating-point exponentials. None of those computations is a proof
dependency.
