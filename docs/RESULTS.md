# Erdős #749: mixed representations, density obstructions and controlled peaks

**Verdict: kernel-verified partial results, not a full close.**
No argument here establishes even positive lower density of a
bounded-representation self-sumset. The strongest unconditional results
distinguish which infinite histories admit large companions, determine
sharp mixed costs in two different regimes, and give new quantitative
obstructions to near-full density at small caps.

[Lean package and replay](../README.md) ·
[Short-pair threshold](ENVELOPE.md) · [Fourth-root minimax](FOURTH.md) ·
[Frozen stages](MIXED.md) · [Angular certificates](ANGULAR.md) ·
[Multiscale construction](CONSTRUCTIONS.md)

## 1. What is proved

Use $\mathbb N=\{0,1,\dots\}$ and
$r_A(n)=\#\{(a,b)\in A^2:a+b=n\}$, **ordered**. Prefixes are $[0,N)$.
Write $H_A(N)$ for the number of holes of $A+A$ in this prefix.

### A sharp threshold for extending infinite histories

Write $r_{D,B}=1_D*1_B$ and let $Q_D(X)$ count **all** ordered pairs
in $D^2$ at nonzero distance less than $X$, with no endpoint cutoff.

* If $r_D$ is bounded and $Q_D(X)\ll X^{p+1}$, every integer $g\ge1$
  admits a disjoint companion $B$ with
  $
     r_B\le2g,\quad r_{D,B}\le(2g+1)(2p+1),\qquad
     |B\cap[0,X)|\gg X^{g/(2g+1)}
  $
  for all large $X$. At $p=0$ no self cap on $D$ is needed.
  Every $r_D\le3$ host satisfies this linear-volume hypothesis.
* Even restricted to $r_D\le4$ and a Sidon response with cube-root
  growth ($g=1$), the worst-case mixed budget is
  [$\Theta(p+1)$](../Erdos749/EnvelopePrice.lean).
* Given **any** integer function $\varphi(X)\to\infty$ there is a
  single $D$ with $r_D\le4$ and $Q_D(X)\le X^{\varphi(X)}$ eventually
  for which every bounded mixed companion satisfies
  $\sup_u |B\cap[u,u+X)|\le X^\eta$ eventually for every $\eta>0$.
  Each nonzero difference has finite multiplicity. For nondecreasing
  $\varphi$, this obstruction exists at cap $c$ **if and only if**
  $c\ge4$ and $\varphi(X)\to\infty$.

The growth exponent by itself is not new; the simultaneous condition
against an arbitrary prescribed host is the extra conclusion.
[Proof and comparison](ENVELOPE.md) ·
[`Partner.polynomial`](../Erdos749/PartnerPositive.lean) ·
[`Envelope.threshold`](../Erdos749/EnvelopeThreshold.lean).

### Fixed caps and unrestricted targets: a sharp fourth-root law

Let $H=t^4$ with $t\ge262144$. For **every** $D$ with $r_D\le4$,
even infinite, some Sidon $B\subset[0,H)$ has $|B|\ge\sqrt H/16$
and $\max_n r_{D,B}(n)\le H^{1/4}$. Conversely one **finite** such
$D$ forces $\max_n r_{D,B}(n)>H^{1/4}/131072$ for every such $B$,
even allowing $r_B\le3$. The mixed target can lie far beyond $H$.

A single infinite Sidon response attains the upper order at all prefix
cutoffs and has critical size along any prescribed calendar
$t_0\ge8$, $t_{i+1}\ge8t_i^2$. A generic cap-four host forces the
reverse order infinitely often on this calendar. The same exponent
holds after amplification to near-full sumsets with a fixed number
of Sidon colours. Both players' self-sumsets can have upper density
at least $1-\varepsilon$; both have lower density zero in the
construction. [Proof and precise colour hypothesis](FOURTH.md) ·
[`Fourth.sharp`](../Erdos749/FourthCost.lean) ·
[`Amp.peaks`](../Erdos749/AmpPeaks.lean).

### Sharp mixed costs with a frozen old prefix

Write $r_{D,F}=1_D*1_F$. Two versions matter:

1. **Arbitrary old set.** Fix an integer $C\ge1$ and set
   $R=\log P/\log\log P$. For every sufficiently large integer $P$
   there is $D\subset[0,P^2)$ of size at most $\min(P,65536P/R^2)$
   and self cap $36R$ such that **every** $F\subset[0,CP^2)$ with
   $|F|\ge P/C$ and self cap $P^{1/32}$ has
   $\max_n r_{D,F}(n)\ge R/128$. In particular no arbitrary-history
   interval construction requiring a fixed self cap and $P^2$ distinct
   sums can replace this order by little-$o$. See
   [`arbitrary_old`](../Erdos749/MixedArbitrary.lean).
2. **Near-full old and new stages.** For fixed $K\ge8$, sufficiently
   large $P$ and all integer $L\ge4(2(2K)^2+1)$, put
   $\Phi=\log(LP)/\log(L\log P)$. There is an explicit choice of
   self cap $B=\Theta_K(\Phi)$, the **same at both stages**, for which
   the following worst-case mixed cost is $\Theta_K(\Phi)$:
   $$
   \max_D\ \min_{G:\,G\cap[0,P^2)=D}\ \max_n r_{D,G\setminus D}(n).
   $$
   Here $D$ and $G$ are confined to their respective prefixes of
   lengths $P^2$ and $(LP)^2$, have ordered self counts at most $B$,
   and each misses at most a $23/K^2$ fraction of its prefix by
   self-sums. Every eligible $D$ has such an extension. One $D$ forces
   the lower bound against all of them. At $N=M^{1+1/(20k)}$ the
   cost is linear in $k$ on explicit infinite families of endpoints.
   See [`sharp_fresh`](../Erdos749/MixedUniform.lean)
   and [`power_fresh`](../Erdos749/MixedThreshold.lean).

**Proof idea.** Sample a small old set in independent rows. For each
response divide its points into disjoint blocks. Count simultaneous
hits of one point per block, and bound overlaps of these events by
the response's additive energy. A finite Janson inequality pays for
**all responses at once**. Interpolation after folding the history
modulo a prime square then turns the small obstruction into a
near-full old stage and supplies the matching upper bound.
[Exact constants, proof and comparison with Hexagon Proposition 5.3](MIXED.md).

The adversary's cap grows when $L$ is fixed. These statements are
about **universal extension**, not about the inevitability of any
particular history in #749.

### A finite-prefix dichotomy

There are absolute $\delta>0$ and $N_0$ such that **for every $N\ge N_0$
and every $A\subseteq\mathbb N$**, even if $A$ varies with $N$,
$$
 \boxed{\quad H_A(N)+
 \sum_{\substack{n<N\\ r_A(n)\ge8}}(r_A(n)-2)(r_A(n)-6)\ \ge\ \delta N.\quad}
$$
This is [`prefix_dichotomy`](../Erdos749/UpperGap.lean).
The second term is a **weighted** cost, not a count of targets.

* Eventual $r_A\le7$ gives an absolute gap below one for
  $\overline d(A+A)$. The proof does not give a convenient numerical
  value for that gap.
* If $r_A$ is bounded and $\underline d(A+A)$ is sufficiently close to one,
  the targets with $r_A\ge8$ have **positive lower density**. For an
  eventual cap $C\ge8$ the lower bound is
  $(\delta-(1-\underline d(A+A)))/((C-2)(C-6))$, taking a common small
  enough $\delta$. See [`PositiveTail`](../Erdos749/PositiveTail.lean).
* A separate, explicit calculation gives the following upper bounds for
  **each** of the lower natural density, upper logarithmic density and
  lower Abel density of $A+A$:

| Eventual ordered cap | Certified ceiling (rounded **up**) | Hole threshold exceeded |
|---:|---:|---:|
| 5 | 0.746870020358 | 0.253 |
| 7 | 0.992946911085 | 0.007 |

In particular $\underline d(A+A)\ge0.993$ forces $r_A(n)\ge8$
infinitely often, without any initial cap. **Do not substitute $0.007$
for the unspecified $\delta$ above.** The exact rationals are in
[`Angular`](../Erdos749/Angular.lean). The
[Abel proof](../Erdos749/Abel.lean) bounds the upper
Abel density of the holes from below, equivalently bounding the lower
Abel density of the sumset.

**Why the uniform result is possible.** Cross a square of weighted
difference sums into a fourth moment on sum fibers. Keep the split
parameter $((a-b)/(a+b+2))^2$: a pair and its reversal have *exactly*
the same parameter, so one can charge two diagonal contributions rather
than one, except at central pairs. Integer polynomial certificates make
this rebate quantitative. A localized inequality on $[J,N)$ has a
left-endpoint cost $O(1+|A\cap[0,J)|^2/(J+1))$ but needs no cap.
For $2J\le N$ the squared count is itself bounded by $14J$ plus the
weighted cost on $[0,N)$. A sufficiently wide fixed-ratio window now
forces the displayed prefix dichotomy. A bound on logarithmic averages
from zero alone would not have justified this step. [Full derivation](ANGULAR.md).

**Comparison.** [Li and Zhang, arXiv:2605.30922](https://arxiv.org/pdf/2605.30922)
give a $25/32$ lower-natural-density ceiling at cap five.
[Jana Hesse, Theorem 1.1, version 0.1.0](https://raw.githubusercontent.com/azxer-gif/erdos-turan-lower-bound-8/17cf026ab0fbc9e91d472743cad5284777e017f6/erdos-turan-lower-bound-8-v0.1.0.pdf)
already proved the qualitative eight-representation assertion for
asymptotic bases and upper-Abel hole thresholds about $0.24776$ and
$0.00632$. The displayed estimates improve these two thresholds.
The preprint's separate parity refinement is not claimed here.
The finite-prefix uniformity and the upper-natural gap address a different
quantifier than the Abel result. The proofs and comparisons are offered
for review, not as a claim of exhaustive priority or peer review.

### A multiscale construction

Given $h\ge1$ and $\varepsilon>0$, set $Y(X)=\lfloor\log\log X\rfloor$.
There exists **one** infinite $A$ with
$$
 \begin{aligned}
 \sup_n r_A(n)&\le144(64\lceil372/\varepsilon\rceil+20)(2h+4)+48,\\
 H_A(XY(X)^i)&\le\varepsilon XY(X)^i \quad (0\le i<h)
                 \quad\text{simultaneously for infinitely many } X.
 \end{aligned}
$$
For **every** sufficiently large $X$ there is also a finite solution with
nested sets at these cutoffs, with the same bound on all their self and
mixed ordered counts. [`finite_loglog` and `infinite_loglog`](../Erdos749/Clusters.lean)
use an integer ratio. This answers a relaxation of
[Tao's second toy problem, comment #5274](https://www.erdosproblems.com/forum/thread/749):
the dependence on $h$ is **linear**, not uniform. The theorem is not a
solution of that toy problem as stated.

A different infinite $A$ has a strictly increasing sequence of near-full
prefixes $M_j$ with $M_{j+1}^h\le M_j^{h+1}$ and cap
$(64\lceil23/\varepsilon\rceil+20)(2h+6)$. This is
[`power_gap_witness`](../Erdos749/Peaks.lean).
Neither inequality bounds the ratio of successive endpoints by a
constant. For **both infinite constructions**, Lean also proves
$\underline d(A+A)=0$.

**How mixed counts are controlled.** Given arbitrary $D\subset[0,p^2)$
and even $k>2$ with $4p^2\binom{|D|}{k}<p^k$ for an odd prime $p$,
[`graph_selection`](../Erdos749/GraphSelection.lean)
gives $S\subset[0,p^2)$ of size $p$ with
$$
   r_{S,S}\le2k,\qquad r_{D,S}<k,\qquad |S+S|\ge p^2/6 .
$$
A monic degree-$k$ graph has $k$ free coefficients. Any forbidden
mixed fiber with $k$ specified distinct old points determines their
values by interpolation. Averaging a quadratic shear also controls
energy. Layer shifts amplify support with *linear* representation cost;
one shared low digit based on [Bhalla's three parabolas](literature.md)
lifts a whole cluster. No short-interval sparsity of the new graph against
the full old diameter is assumed. [Full construction](CONSTRUCTIONS.md).

### What one hostile history can force

Four is the smallest ordered host cap at which a single $D$ can
force **every** companion with $r_{D,B}\le k+1$ to have at most
$(1+5s)^k$ points per interval of length $2^s$, simultaneously for
all $k$. The exponent is attained for that same host. A finite test
against all responses of size $>2^{11L}$ in width $2^{65L}$ can be
installed after any cap-four prefix of length $2^L$ and force $L+2$
mixed representations. Its required target range has sharp order
$2^{\Theta(L^2)}$. [Templates, sharpness and reach](TRAPS.md).

For generic hosts of any cap $c\ge4$, every $B$ with
$\underline d(B+B)>0$ has $r_{D,B}(n)>\sqrt{\log_2 n}/32$ infinitely
often, even without a cap on $B$. For $r_B<2^{k+1}$ and growth
$\gg X^\beta$ at any rational $\beta>(1-3^{-k})/2$, the lower bound
improves to $\gg_{k,\beta}\log n/\log\log n$. The latter applies to
known Sidon sequences, so is nonvacuous independently of #749.
[Genericity](GENERIC.md) · [Digit tests](DIGIT-TESTS.md).

### Necessary complexity at the square-root scale

The following are unconditional obstructions to several ways of filling
the intermediate scales. They are **not** global obstructions to all
bounded-representation sets.

* **Sidon coordinates.** If every prefix is covered by a fixed
  number of arbitrary prunings of products of a fixed number of
  Sidon alphabets (even with changing labels and bounded carries),
  then $A+A$ has uniformly zero logarithmic density on long moving
  logarithmic windows, without a self-cap assumption.
  [Precise palette model and proof](LABELS.md).
* **Digit cuts.** With ordered cap $C<2^k$, a set of size
  $\gg 2^{sk}$ in $[0,4^{sk})$ has rank exponential in $s$ at one of
  the $k-1$ cuts after $is$ base-four digits. The result also bounds
  rectangle covers; it does not assume digit independence.
  [Proof and a second estimate allowing different deletions at each cut](RANK.md).
* **Residues.** If $\overline d(A+A)=d>0$ and $r_A\le C$, put
  $H(t)=\min_{q\ge t}|A\bmod q|$ for $t\ge1$. Then
  $\sum_{i\ge0}4^i/H(4^i)^2\le48C/d$ and $\sum_{t\ge1}H(t)^{-2}<\infty$.
  Thus $|A\bmod q|/\sqrt q\to\infty$ over **all** moduli. A different
  finite recursion yields a power saving for small projections and
  subpower growth under either consistent high-digit or low-digit
  deletion. [Proof](PROJECTIONS.md).
* **Real affine maps.** For prefixes $Z_j=A\cap[0,p^j)$, fix $R$.
  Let $e_j$ count the fewest points outside $R$ arbitrary real affine
  images of $Z_{j-1}$, rechosen at each step. Under a uniform cap,
  $e_j$ and $|Z_j|$ have the same upper exponential growth rate.
  Positive lower density of $A+A$ forces $e_j\gg p^{j/2}$ at least once
  in every sufficiently late window of some fixed length.
  [Proof, also for nonnested levels](AFFINE.md).
* **Sharp multiplicative example.** Three pure dilations per step
  suffice for a Sidon set with $\log |A\cap[2^n,2^{n+1})|$ of order
  $n\log\log n/\log n$. The order is optimal for any bounded dilation
  menu, even allowing bounded exceptions and dropping the sum cap.
  A separate estimate proves exponential loss from square-root size
  for multiplicative product trees under a uniform cap.
  [Proof and exact assumptions](CUBES.md).

## 2. The residual barrier

For $A(N)=|A\cap[0,N)|$ and any finite cap $C>0$,
$$
 \frac{A(\lfloor N/2\rfloor)^2}{C}
 \ \le\ |(A+A)\cap[0,N)|\ \le\ A(N)^2 .
$$
The left inequality counts ordered pairs summing below $N$ and the
right one needs no cap. In particular, the *apparently weaker* target
$\underline d(A+A)>0$ with bounded $r_A$ is **equivalent** to
$\liminf A(N)/\sqrt N>0$ for such a set. See
[`positive_iff_growth`](../Erdos749/Threshold.lean).
The big-O condition from #749 gives a global cap by enlarging an eventual
one over finitely many indices.

[Pliego, arXiv:2405.04154v2, Theorem 1.1 and (1.4)](https://arxiv.org/pdf/2405.04154v2)
obtains growth $\gg X^{g/(2g+1)}$ for unordered $B_2[g]$ sets and
explicitly records the conjectural zero liminf at exponent $1/2$.
The exponent falls short for every *fixed* $g$. Bounds on a **limsup**
count do not provide the required skeleton. No positive-liminf
counterexample to (1.4) was located. A disproof of #749 would imply
[Erdős–Turán #28](https://www.erdosproblems.com/28), since a bounded
asymptotic basis would witness #749 for every $\varepsilon$.

**Exact finite test.** Let $T(k,C,N)$ require a finite
$F\subset[0,N)$ such that $r_F(n)\le C$ and $kH_F(n+1)\le n+1$ for
every $n<N$. Then
$
      \text{#749}\quad\Longleftrightarrow\quad
      \forall k\ge1\ \exists C\ \forall N\ \ T(k,C,N).
$
For the forward implication, use half the desired error, then pad
the initial segment to cover the early prefixes. Padding $M$ entries
costs at most $3M$ in the global cap. The reverse implication uses
compactness; the finite solutions need not have been chosen compatibly.
This method is related to the finite-prefix approach to exact bases in
[Borwein, Choi and Chu, Section 2](https://www.sfu.ca/~schoia/paper/erdos.pdf).
Moving $\exists C$ **ahead** of $\forall k$ in these anchored tests
is equivalent to a bounded asymptotic basis, hence the negation of
#28. The same is true of a single cap with $k=N+1$. The order of
these quantifiers matters.
[`finite_iff`](../Erdos749/FiniteTable.lean) ·
[`uniform_iff`, `diagonal_iff` and `erdos_turan_guard`](../Erdos749/FiniteGuards.lean).

**A topological guard.** For any fixed positive density target the
solution class is either empty at all caps, or dense and meagre at
every sufficiently large cap. A witness of cap $k$ can be transformed
to extend any prescribed finite prefix at unchanged cap $c\ge144k+48$,
without losing lower density. Thus the generic obstruction above is
**not** a disproof. [Completion and dichotomy](GENERIC.md).

Two gaps in a possible gluing proof are worth distinguishing:

1. The simultaneous prefix and short-interval requirements in
   [the original dossier, Section 8.6](literature.md) are inconsistent.
   Covering $(1-\eta)p$ positive targets by $p$ already needs
   $\ge\sqrt{(1-\eta)p}$ elements in $[0,p]$, itself an interval
   shorter than $2p$ for large $p$. Moreover, density one alone
   is not cofiniteness, and a zero lower density conclusion rules out
   #749 with, for example, $\varepsilon=1/2$, **not** $\varepsilon=1$.
2. The graph selection test uses $|D|$, not the old diameter. At
   comparable scales its union bound fails for fixed $k$ and
   $|D|\asymp p$. The adversarial theorem additionally proves that
   **size alone cannot suffice** for a uniform mixed cap in that
   regime. A positive construction could instead coordinate its old
   stages to avoid hostile histories. The missing step is such control
   at **every** late prefix, or an obstruction uniform in the allowed cap.

## 3. Computational record and reproduction

All scripts below use Python's standard library. The recorded run used
Python 3.14.4 with assertions enabled. Both independent certificate
checks and all sixteen probes reproduced their text logs byte for byte.
From this directory, in Bash:

```bash
set -eo pipefail
for name in probe polynomial_probe lift_probe certificate angles rank_probe \
            box_probe projection_probe affine_probe cube_probe dyadic_probe mixed_probe \
            label_probe finite_probe trap_probe digit_probe fourth_probe partner_probe
do
  python3 -B "$name.py" | diff -u "$name.txt" -
done
```

| Script and raw output | Scope and a check value |
|---|---|
| [`partner_probe.py`](partner_probe.py) · [log](partner_probe.txt) | Both potential increments recomputed pointwise at five toy scales; 206 templates, 513 host points, all 65,536 response masks. |
| [`fourth_probe.py`](fourth_probe.py) · [log](fourth_probe.txt) | 120 peeling tests. All 6,252 seven-point cap-three responses in width 26 trigger a designated three-hit target in a cap-four host. |
| [`digit_probe.py`](digit_probe.py) · [log](digit_probe.txt) | 675 three-level templates at $p=3,5,7$; largest mixed counts two within levels and one between levels. |
| [`trap_probe.py`](trap_probe.py) · [log](trap_probe.txt) | 101 normalised templates; for all 65,536 masks the mixed peak equals the longest falling pattern. |
| [`finite_probe.py`](finite_probe.py) · [log](finite_probe.txt) | 330 independent prefix counts matched; tests through width 24. |
| [`label_probe.py`](label_probe.py) · [log](label_probe.txt) | Four possible label pairs at one base-seven gap, plus 36 prime-slope colour pairs. |
| [`mixed_probe.py`](mixed_probe.py) · [log](mixed_probe.txt) | Exhaustive small masks and four sampled hostile histories against all qualifying responses. One cap-four history forces at least three mixed representations against each of 190 four-element Sidon responses in $[0,12)$. Both ends of the uniform calibration were checked with exact integers. |
| [`probe.py`](probe.py) · [log](probe.txt) | Multi-slope unions through $p=47$, affine/quadratic shifts at neighboring primes through $(211,431)$, a cascade $13,173,29947$, and a two-plane finite-field shift test. At $p=47$ four compatible triples reached $8620/8836$ overall, yet the prefix $[0,p)$ had only one sum. |
| [`polynomial_probe.py`](polynomial_probe.py) · [log](polynomial_probe.txt) | Exhaustive monic quartics at $p=5,7,11,13,17$ and sextics at $7$; $247{,}398$ graphs. Also five 32-layer greedy amplifications. |
| [`lift_probe.py`](lift_probe.py) · [log](lift_probe.txt) | Carry coverage and mixed caps through $p=71$; an illustrative nested example covers $18186/18252$ at the last endpoint. |
| [`certificate.py`](certificate.py) · [log](certificate.txt) | 343 rational interpolation checks and sample energy identities for the independent cubic certificate. |
| [`angles.py`](angles.py) · [data](angles.json) · [log](angles.txt) | Integer Bernstein numerators for both angular certificates, exact rational prices and byte comparison with regenerated Lean source. |
| [`rank_probe.py`](rank_probe.py) · [log](rank_probe.txt) | All 65,536 subsets of $[0,16)$ for the additive cut budget. |
| [`box_probe.py`](box_probe.py) · [log](box_probe.txt) | All 65,535 nonempty subsets of $[0,16)$ for independent resampling. |
| [`projection_probe.py`](projection_probe.py) · [log](projection_probe.txt) | All 16,384 subsets of $[0,14)$, every modulus 1 through 14, and 1,440 pruned translates. |
| [`affine_probe.py`](affine_probe.py) · [log](affine_probe.txt) | 58,520 line cutoff tests and optimal one-/two-map errors on 1,910 six-element Sidon sets. |
| [`cube_probe.py`](cube_probe.py) · [log](cube_probe.txt) | Five pairs of primes; 1,024 squarefree products tested for the Sidon property. |
| [`dyadic_probe.py`](dyadic_probe.py) · [log](dyadic_probe.txt) | 32 odd cores with unrestricted powers of two, 46 transitions and the 351-point final prefix. |

**Limits of these experiments.** At the last cascade stage the search
was only through $N=5{,}985{,}800$, not the full block. Its minimum
on the tested range was $651022/4896099$ at $N=4{,}896{,}099$, despite
a mixed peak of just five in this window. For $(211,431)$ the sampled
shifts did not lower the mixed peak of 24. The table experiment used two
planes in $\mathbb F_p^4$, **not** a verification of the full 16-plane
construction. The experiments informed the choice of strategy; no
numerical search, solver or conjectural independence enters the proofs.

## 4. Formal verification

[`Setup.lean`](../Erdos749/Setup.lean) reproduces the
density and ordered-convolution definitions and the proposition from
[Formal Conjectures, pinned source](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/749.lean).
`Erdos749.erdos_749` is deliberately a **definition of the open
proposition**, not a theorem asserting it. The exact type has a
definitional-equality check in
[`CheckAxioms.lean`](../CheckAxioms.lean).

From `lean/erdos-749` in a clean checkout, using the pinned toolchain and
the Mathlib release cache:

```bash
lake exe cache get
lake build
lake env lean CheckAxioms.lean
lake env leanchecker --fresh Erdos749
```

The [package README](../README.md) records the exact
build and verification outputs. The kernel checks the statements in the
package, not novelty, the literature survey or the still-open target.
