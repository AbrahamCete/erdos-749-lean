# A sharp fourth-root law for mixed representations

Let $r_{D,B}(n)=|(n-D)\cap B|$, $r_D=r_{D,D}$, $B_H=B\cap[0,H)$.
Caps count **ordered** pairs. Put
$$
      M_D(B;H)=\sup_{n\ge0} r_{D,B_H}(n).
$$
The supremum is over **all targets**, not just $n<H$. This is important:
a host may test a small response at a very remote sum.

## The finite minimax theorem

For $t\ge262144$ an integer and $H=t^4$,
$$
  \frac{t}{131072}<
     \sup_{r_D\le4}
     \ \min_{\substack{B\subset[0,H),\ |B|\ge\sqrt H/16\\r_B\le2}}
       M_D(B;H)
  \ \le t.                                                          \tag{1}
$$
The upper bound permits an **infinite** host. The lower bound needs
only a finite host and still holds when the responder may use $r_B\le3$.
Both self caps are fixed as $H$ grows.
[Lean: `Fourth.sharp`](../Erdos749/FourthCost.lean).

A second theorem below obtains the same exponent for **near-full
sumsets**, using a bounded number of Sidon pieces. There is a single
infinite response with the upper estimate at *every* prefix and the
prescribed density peaks. A single host forces the reverse estimate at
infinitely many of the prescribed peaks, even against responses that
can be changed from one peak to the next.

These statements differ from [the two-stage minimax](MIXED.md), where
the old host is confined to the previous scale and its permitted self
cap can grow. They do not prove a lower-density statement about one
self-sumset.

## Proof of the upper bound: peel, then reflect once

**Reflection lemma.** Let $r_D\le c$ and $V\subset[0,M]$ be finite.
If $c|V|\le k(k+1)$ there is some $U\subset V$ such that either
$U$ or $M-U$ has at least $|V|/2$ points and mixed cap $k$ against $D$.

Begin with all of $V$ active. As long as some target $n$ sees more
than $k$ active points, remove the entire set $T$ of active points
with $n-x\in D$. Its reflection
$$
                 M-T=(M-n)+(n-T)
$$
is a translate of a subset of $D$ (the translation can be negative).
It therefore costs at most $c$ against $D$ at **every** target.
After $j$ removals, $j(k+1)\le|V|$. The reflected union of all removed
pieces costs at most $jc\le k$; the remainder costs at most $k$ by the
stopping rule. Keep the larger side. Uniform separation and any
self-cap bound on $V$ survive restriction and reflection.
[`peel`](../Erdos749/FourthPeel.lean) ·
[`choice`](../Erdos749/FourthChoice.lean).

For $t\ge8$, take a prime $t^2/8<p\le t^2/4$ by Bertrand's postulate.
The standard quadratic Sidon set
$$
       V=\{2px+(a x^2\bmod p):0\le x<p\},\qquad a\ne0\bmod p,
$$
has $p$ elements, gaps at least $p$ and maximum below $2p^2\le t^4/8$.
For $c=4$ and $k=t$ the lemma gives a Sidon seed $F$ of size
$>t^2/16$. More generally a host of cap at most $4b^2$ costs at most
$bt$. [`sample`](../Erdos749/FourthUpper.lean).

## Proof of the lower bound: one digit suffices

Take $d\ge1$, $t\ge1024d^2$ and set
$$
       Q=(16dt)^2,\quad L=\lfloor t/(512d^2)\rfloor,\quad
       H=t^4,\quad P=H^{8L}.
$$
Given **any** cap-$c$ prefix $F_0\subset[0,dt)$, $c\ge4$, there is
$G\subset[0,P)$ with cap $c$ and the same prefix such that
$$
 \begin{split}
   T\subset[0,H),\quad |T|\ge t^2/d,\quad r_T\le3,\quad u+T\subset B\\
   \Longrightarrow\quad
    \exists n\in[u+H,u+P):\quad
           r_{G,B}(n)>t/(512d^2).                                    \tag{2}
 \end{split}
$$
[`test` and `frozen`](../Erdos749/FourthCost.lean).

Use the [digit test](DIGIT-TESTS.md) with a quadratic Sidon alphabet
$V\subset [0,Q/2)$ whose size and gaps are both at least $dt$ and
$2Q\le256dt|V|$. Consider all $(L+1)$-point samples $U\subset[0,H)$
with distinct marks $v(x)\in V$ satisfying
$$
                   (x\bmod Q)+v(x)=z\qquad(x\in U).
$$
There is **no** condition on the higher digits. The Lean catalogue
also allows the higher-level tests, but already the lowest level forces
a hit. If $T$ avoids these samples, select one representative per
occupied residue and count its pairs with $V$, grouped by $z$.
Each group has at most $L$ pairs. Writing $P_Q(T)=|T\bmod Q|$ gives
$$
        P_Q(T)\le2QL/|V|\le256dtL\le t^2/(2d).
$$
[`little`](../Erdos749/FourthDigit.lean).

The cap $r_T\le3$ permits at most two presentations of any fixed
positive difference. Every nongreatest point of a residue class has
a later point a positive multiple of $Q$ away. Therefore
$$
 |T|\le P_Q(T)+2\big(\lfloor t^2/(16d)\rfloor+1\big)<t^2/d,
$$
a contradiction. This is the first step of [the projection
inequality](PROJECTIONS.md).
[`extract`](../Erdos749/FourthThreshold.lean).

Install one reflected copy of each sample at a separate
[Sidon address](DIGIT-TESTS.md#4-packing-and-the-rate). Distinct
sample blocks have mixed cap two by the marked-sum property, and the
old prefix has mixed cap one by spacing. Different unordered address
pairs cannot contribute at the same target. This proves (2); taking
$d=16$, $c=4$, $F_0=\varnothing$, $u=0$ proves the lower half of (1).

## One response at all cutoffs

Fix any sequence $t_0\ge8$, $t_{i+1}\ge8t_i^2$. For **every** host
$r_D\le4$ a single Sidon set $B$ satisfies
$$
 |B_{t_i^4}|\ge t_i^2/16\quad\text{for all }i,\qquad
 M_D(B;N)^4\le 64N\quad\text{for every }N.                             \tag{3}
$$
Append the seed at height $\lfloor t_i^4/4\rfloor$. The old set lies
below $\lfloor t_i^2/8\rfloor$, the new seed's separation. The
old-old, old-new, and new-new sum bands are disjoint. Hence the union
stays Sidon. The old set has at most $t_i$ points by its self cap,
and the new seed costs at most $t_i$ against $D$. Once a new point
appears in a prefix of length $N$, $4N\ge t_i^4$; this gives (3).
[`extend`](../Erdos749/FourthStage.lean) ·
[`on_calendar`](../Erdos749/FourthSchedule.lean).

For a residual set of cap-four hosts, (2) holds for each $d$ at
infinitely many prescribed $t_i$. Indeed, requiring one such finite
test above an arbitrary cutoff gives an open dense set, because the
old prefix can be frozen. Intersect over the countable parameters,
**not over responses**. Thus even the particular $B$ in (3) pays
$M_D(B;t_i^4)>t_i/131072$ infinitely often. The host can simultaneously
have $(D+D)$ prefix density at least $1/8$ infinitely often and all
the [universal mixed obstructions](GENERIC.md).
[`generic_lower`](../Erdos749/FourthGeneric.lean) ·
[`matching_pair`](../Erdos749/FourthMatch.lean).

## Amplification to near-full sumsets

Fix $K+6=J^4\ge3082$ and $t_0\ge8$, $t_{i+1}\ge8(K+6)t_i^2$.
Put $H_i=(Jt_i)^4$. For every host $r_D\le4b^2$ there is **one** $B$
covered by $2K$ Sidon sets with
$$
 \begin{gathered}
  r_B\le64K+40,\qquad
  \frac{|(B+B)\cap[0,H_i)|}{H_i}\ge1-\frac{1541}{K+6}
         \quad\text{for all }i,\\
  M_D(B;N)\le 2K(b+1)N^{1/4}\qquad(N\ge0).                            \tag{4}
 \end{gathered}
$$
Conversely, for a residual set of hosts of any cap $c\ge4$, infinitely
many indices $i$ have the following property **for all** responses:
if $B_{H_i}$ is covered by $2K$ Sidon sets and $(B+B)$ has prefix
density at least $1/2$ at $H_i$, then
$$
                 M_D(B;H_i)>\frac{H_i^{1/4}}{512(4K)^2}.               \tag{5}
$$
The covers in (5) may change at each cutoff. No cap on $B$ is needed
for (5), but the number of colours matters: a bounded self cap alone
is **not** known here to imply (5).
[`upper`](../Erdos749/AmpWaves.lean) ·
[`generic_rate`](../Erdos749/AmpRate.lean).

For (4), set $Q=t_i^4$. The seed $F$ above has
$|F+F|\ge |F|^2/2>Q/512$. Use two translates of $F$ at each layer
$j=0,\ldots,K-1$, with shifts
$$
                  (2+j)Q,\qquad (2+j)Q+w_j,\quad 0\le w_j<3Q.
$$
For each still-missing residue $r<Q$, exactly $|F+F|$ shifts $w$ give
$2Q+r\in w+F+F$. By averaging, choose $w_j$ covering at least
$1/1536$ of the remaining residues. A hit in layer $j$ covers
$(6+\ell)Q+r$ for **every** $j\le\ell<K$, by pairing the shifted
copy with the unshifted one in layer $\ell-j$. Total misses are at
most $6Q+1535Q=1541Q$. For a fixed layer and target, only eight
partner layers can contribute, and each costs at most eight ordered
pairs. The old-new mixed cap is at most $20$ before doubling.
Together this gives the stated self cap.
[Greedy averaging](../Erdos749/Greedy.lean) ·
[Layer count](../Erdos749/Layers.lean).

Follow each of the $2K$ translate indices separately through the
construction. Each colour stays Sidon by the same separation
argument as in (3), and its old portion contributes at most $t_i$,
its new portion at most $bt_i$. No new point enters before $2Q$.
This proves the all-cutoff bound. For (5), half coverage forces at
least $\sqrt{H_i}/2$ summands below $H_i$. One Sidon colour contains
at least $\sqrt{H_i}/(4K)$ of them, so (2) with $d=4K$ applies.
[`fresh`](../Erdos749/AmpStep.lean) ·
[`high`](../Erdos749/AmpPigeonhole.lean).

**Simultaneous consequence.** For any $\varepsilon>0$ the two sets
can both have bounded self representations and both self-sumsets
can have upper density at least $1-\varepsilon$, while (4) and (5)
hold for that very pair. The host can also have the prescribed
[log-log clusters](CONSTRUCTIONS.md). The two calendars need not
coincide. Both lower densities are zero, and $B+B$ even has upper
logarithmic density zero by [the colour obstruction](LABELS.md).
[`both`](../Erdos749/AmpBoth.lean) ·
[`peaks`](../Erdos749/AmpPeaks.lean).

## Computational check

[`fourth_probe.py`](fourth_probe.py) exercises both outcomes of peeling
on 120 instances, with primes $11,23,47,97,193$. A separate tiny test
uses the cyclic Sidon alphabet $\{0,1,3,9\}\bmod13$ and two possible
high digits. It takes all 416 marked triples (using congruence, valid
for this cyclic alphabet), places them at separated addresses, and
checks the entire 1,248-point host's self cap. Among all 657,800
seven-point subsets of $[0,26)$, 6,252 have ordered cap at most
three, including ten Sidon sets; every one triggers a designated
three-hit target. These are small analogues, not the proof of (1).
[Exact output](fourth_probe.txt).
