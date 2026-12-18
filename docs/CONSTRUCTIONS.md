# Recurrent peaks and clusters at prescribed scales

**What this proves.** For any fixed number of scales one can prescribe very close
multiplicative gaps between near-full prefixes, with a representation cost **linear**
in that number. This does not give a single cap as the number of scales tends
to infinity. Both infinite constructions below have lower density of their
sumsets **equal to zero**.

All intervals are half-open. Write $r_{D,E}(n)$ for the number of **ordered**
pairs with sum $n$, $r_D=r_{D,D}$, $H_D(M)=|[0,M)\setminus(D+D)|$.
Lean references are to [`Erdos749.Packets`](../Erdos749)
and its subnamespaces `Lift` and `Clusters`. The proofs use ordinary prime
fields, not an independence assumption on collisions.

## Two statements

Let $h\ge1$ be an integer and $\varepsilon>0$.

1. **Controlled gaps between recurrent peaks.** There exist $A\subseteq\mathbb N$
   and a strictly increasing sequence $M_j$ such that
   $$
   M_{j+1}^h\le M_j^{h+1},\qquad H_A(M_j)\le\varepsilon M_j,\qquad
   \sup_n r_A(n)\le(64\lceil23/\varepsilon\rceil+20)(2h+6).
   $$
   In particular $\overline d(A+A)\ge1-\varepsilon$. The inequality controls
   powers, **not** the ratio $M_{j+1}/M_j$.
   [`power_gap_witness`](../Erdos749/Peaks.lean).

2. **Prescribed clusters.** Set $Y(X)=\lfloor\log\log X\rfloor$ (natural
   logarithms). There is **one** $A$ such that for infinitely many $X$,
   simultaneously for $0\le i<h$,
   $$
   H_A(XY(X)^i)\le\varepsilon XY(X)^i,\qquad
   \sup_n r_A(n)\le144(64\lceil372/\varepsilon\rceil+20)(2h+4)+48 .
   $$
   There is also a finite solution for **every** sufficiently large $X$:
   nested $P_i\subseteq[0,XY(X)^i)$ with these hole bounds and this same
   bound on all $r_{P_i,P_j}$. In fact $Y$ can be **any** integer larger
   than a threshold depending on $h,\varepsilon$, as long as
   $X>98(\lceil372/\varepsilon\rceil+6)Y$.
   [`finite_geometric`](../Erdos749/ClusterBuild.lean),
   [`finite_loglog`, `infinite_loglog`](../Erdos749/Clusters.lean).

These are two constructions, not a simultaneous assertion about the same
$A$. For $0<\varepsilon\le1$ both bounds are $O(h/\varepsilon)$. The second
result addresses the scale pattern in [Tao's second toy problem, comment
#5274](https://www.erdosproblems.com/forum/thread/749), with an integer
rounding convention. It gives nested sets and total rather than just mixed
control, but **not** the requested uniformity in $h$.

## 1. Avoiding an arbitrary old set

Let $p$ be an odd prime, $k>2$ even, and $D\subset[0,p^2)$. If
$$
                 4p^2\binom{|D|}{k}<p^k,                         \tag{1}
$$
then there is a graph
$$
 S=\{x+p[f(x)]_p:0\le x<p\}
$$
of a monic polynomial of degree $k$ over $\mathbb F_p$ with
$$
 |S|=p,\qquad r_S\le2k,\qquad r_{D,S}<k,\qquad |S+S|\ge p^2/6 .
$$
Here $[\,\cdot\,]_p$ is the least nonnegative representative.
[`graph_selection`](../Erdos749/GraphSelection.lean).

* **Self sums.** Fix the target and the carry in the low base-$p$ digit
  (two possibilities). Then $f(x)+f(s-x)$ is prescribed in the field.
  Its leading coefficient is $2$, so it has at most $k$ roots.
* **Mixed sums.** A violation fixes a target $n<2p^2$ and $k$ distinct old
  elements $d$ for which $n-d$ lies on the graph. The corresponding
  abscissae are distinct: a graph has only one point above each abscissa.
  Those $k$ values determine the $k$ free coefficients by interpolation.
  At most $2p^2\binom{|D|}{k}$ coefficient vectors are bad. This argument
  uses $|D|$, **not** the diameter of $D$.
* **Large support.** In each family $f_a=f+aX^2$, nontrivial quadruples
  satisfying $x+y=z+w$ in the field can contribute to the integer energy
  for at most one $a$. Indeed, equality of $x^2+y^2$ and $z^2+w^2$ as well
  would determine the unordered pair. There are at most $p^3$ quadruples
  with the linear relation and at most $2p^2$ trivial ones. Averaging over
  $a$ gives energy at most $3p^2$ on average, also when the starting
  coefficient vector is uniform. By (1) strictly more than half the
  vectors pass the mixed test. Some passing vector has energy at most
  $6p^2$. Cauchy–Schwarz gives the claimed support.

The even degree and the free quadratic coefficient serve different purposes.
The proof of (1) is effective as a finite search. In particular it is not a
claim that all graphs satisfying the self bound have large support.

## 2. Amplification with linear rather than quadratic cost

Put $Q=p^2$, $T=S+S$. Take $K$ layers. Each layer $j=0,\dots,K-1$ contains
both $S+(2+j)Q$ and $S+(2+j)Q+w_j$, where $0\le w_j<3Q$.
For any remaining set of residues $R\subset[0,Q)$,
$$
  \sum_{0\le w<3Q}|\{u\in R:2Q+u\in T+w\}|=|R||T|.
$$
Each $(u,t)\in R\times T$ determines one $w=2Q+u-t$ in range. Choose
$w_j$ greedily to leave at most $17/18$ of the remaining residues. In
the block $(6+\ell)Q+[0,Q)$ we can use **every** $j\le\ell$: pair
the shifted layer $j$ with the unshifted layer $\ell-j$. Summing the
geometric residuals costs at most $17Q$ and the six startup blocks cost
$6Q$.

Thus the packet $P$ lies in $[2Q,(K+6)Q)$, has size at most $2Kp$ and
$H_P((K+6)Q)\le23Q$. For a fixed target there are at most eight possible
values of $i+j$, at most $K$ layer pairs for each and four choices of
shifted/unshifted status. For a mixed sum with $D$ at most five layers
can contribute. Therefore
$$
                  r_P\le64kK,\qquad r_{D,P}\le10k.
$$
See [`Greedy`](../Erdos749/Greedy.lean),
[`Layers`](../Erdos749/Layers.lean) and
[`Packet`](../Erdos749/Packet.lean). The initial gap
is a feature, not a hidden prefix-coverage hypothesis.

## 3. Changing prime without losing the global cap

Fix an integer $s>0$ and take $k=2s+4$. After a scale $p$, maintain
$|D|\le4Kp$ and $\max D<(K+6)p^2$. A sufficiently large initial prime
depending on $K,s$ ensures that **any** prime $q$ with $p^{s+1}<q^s$
is admissible for the next packet. In fact $q^2>(K+6)p^2$, and the power
gap makes $4q^2(4Kp)^k<q^k$ for large $p$:
$(k-2)(1+1/s)-k=2/s>0$. This implies (1); also $q>2p$, so the size
invariant persists. The new packet starts at $2q^2$, beyond all old
self sums. The two orientations of the mixed sums cost $20k$ in total.
Hence the invariant cap is $(64K+20)k$, **not a sum over past stages**.
[`PrimeStep`](../Erdos749/PrimeStep.lean),
[`Stages`](../Erdos749/Stages.lean).

For theorem 1 choose $s=h+1$ and a prime just above $p^{1+1/s}$ by
Bertrand's theorem. For $M=(K+6)p^2$ one obtains
$M_{\rm next}^s\le16^s M^{s+1}$. Discarding finitely many starting
endpoints absorbs the $16$, giving the stated inequality with $h$.
The union stabilizes on each bounded prefix, so the global cap holds.
At cutoff $q^2$ before the next packet, however, there are at most
$(4Kp)^2$ possible old sums and $q/p\to\infty$.
Consequently the liminf is zero.
[`Assembly`](../Erdos749/Assembly.lean).

For theorem 2 take $s=h$ and prescribe $r_i=Y^{i+1}$. Choose primes
$r_i<q_i^2\le4r_i$. For sufficiently large $Y$ and $i+1<h$,
$(4r_i)^{h+1}<r_{i+1}^h$. Thus the preceding construction gives **one**
finite index set $D$ of positive integers with cap $(64K+20)(2h+4)$ and
$$
              H_D((K+6)r_i)\le92r_i,\qquad 0\le i<h.             \tag{2}
$$
Indeed, the chosen endpoint can be up to four times the prescribed one;
we count all the holes up to that larger endpoint. More generally
[`index_schedule`](../Erdos749/IndexStages.lean)
does this for schedules of any finite length with the requisite power gap.
Only the gap parameter, not the length of such a schedule, enters its cap.

## 4. A single shared low digit for a whole cluster

This is a reversed-digit variant of the three-parabola construction in
[Bhalla's notes](https://www.erdosproblems.com/forum/thread/749), not a
claim of priority for the finite-field covering identity.

For a prime $p>7$ choose a nonsquare $m\in\mathbb F_p$ avoiding
$-1,-1/3,-3$. There are at least five nonsquares. Set
$$
 \mathcal S=\{m+1,m(m+1),2m\},\quad L=2p^2,\quad
 U=\{2pu+[au^2]_p+ip:a\in\mathcal S,\ 0\le u<p,\ i=0,1\}.
$$
No two slopes sum to zero. To represent $(x,y)$ by the sum of two
parabola points, write either $y-mx^2=t^2$ or $y-mx^2=mt^2$.
In the first case use the first two slopes at $(mx+t)/(m+1),(x-t)/(m+1)$;
in the second use the last slope twice at $(x+t)/2,(x-t)/2$.

For each pair of slopes and switches there are at most two solutions
to a fixed integer target: subtract the switches, take the quotient by
$2p$ (the raw quadratic values do not carry), then solve the quadratic
over the field. Thus $r_U\le72$. Every residue $r\in[0,L)$ is represented
by $r$ or $r+L$. To see this, write $r+L=2pd+c$ with $p\le c<3p$.
Then $p-1\le d\le2p-1$. Apply the field covering to $(d,c)$ reduced
modulo $p$. The sum of the abscissae is $d$ or $d-p$, and the two
switches add exactly the missing multiple of $p$ in the low digit.
See [`Parabolas`](../Erdos749/Parabolas.lean),
[`LowDigit`](../Erdos749/LowDigit.lean) and
[`Modulo`](../Erdos749/Modulo.lean).

Inflate $D$ to $Z=LD+U$. There are two possible carries, giving
$r_Z\le144\sup r_D$. Choose one good carry **separately for each
residue**. Among the first $T$ indices, at most $H_D(T)+1$ fail for that
carry, so $H_Z(LT)\le L(H_D(T)+1)$. Since each row of length $2p$ has at
most six points, $r_{F,U}\le12$ for $F\subset[0,2p)$, and
$r_{F,Z}\le24$. This sparsity is used only between widely separated
**clusters**. Within the cluster, (1) controls the full convolution.
[`Inflation`](../Erdos749/Inflation.lean),
[`InflateHoles`](../Erdos749/InflateHoles.lean),
[`InflateMixed`](../Erdos749/InflateMixed.lean).

Given an old set below $R\ge7$, take $X>2(K+6)YR^2$. Bertrand gives
$p>R$ with $X\le(K+6)YL\le4X$. From (2) we get
$$
 H_Z(XY^i)\le L(92Y^{i+1}+1)\le\frac{372}{K+6}\,XY^i.
$$
All indices are positive, so $Z$ starts past all old sums; the mixed
charge adds at most $48$ once, not once per old cluster. Intersecting with
each target prefix preserves all sums below its endpoint, giving the
finite nested version.

Finally, $Y(X)\to\infty$ and $Y(X)^2\le2X$ eventually, so for any
previous finite set we can choose arbitrarily large admissible $X$.
Taking the old cutoff larger than a growing multiple of its squared
cardinality also forces arbitrarily poor prefixes before subsequent
clusters. Passing to the stabilized union proves both the claimed positive
assertion and the zero lower density.
[`ClusterChain`](../Erdos749/ClusterChain.lean),
[`ClusterDensity`](../Erdos749/ClusterDensity.lean).

## What the proof cannot do

If $|D|\asymp p$ at the new prime and $k$ is fixed, the ratio
$4p^2\binom{|D|}{k}/p^k$ grows on the order of $p^2$. The sufficient
test (1) then fails. This is a failure of a union bound, **not** a proof
of inevitable large mixed multiplicities. More generally, repeated
constant-ratio scales cannot use the indicated power-gap schedule with
$s$ fixed. The cluster construction does not cure that gap: it gives a
uniform digit, but not a uniform cap on the index sets as $h\to\infty$.
