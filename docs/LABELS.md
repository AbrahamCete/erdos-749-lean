# Difference palettes: logarithmic sparsity without a sum cap

**Theorem.** Suppose that every finite prefix of $S\subseteq\mathbb N_0$
is covered by at most $d$ sets with $r$ labels and palette size at most
$g$, in the sense below. For every $\eta>0$ there is $B\ge0$ such that
for all $0\le M\le N$,
$$
  \sum_{\substack{M\le n<N\\n\in S+S}}\frac1{n+2}
  \le \eta\log\frac{N+1}{M+1}+B.                                      \tag{1}
$$
In particular $\overline d_{\log}(S+S)=\underline d(S+S)=0$.
There is **no** assumption on $r_S$ itself. The covers, alphabets and
labels can change arbitrarily with the cutoff. Equation (1) is uniform
over the starting point of a logarithmic window; an estimate just for
$M=0$ would not give this.
[Lean: `windows`, `log_zero`, `lower_zero`](../Erdos749/LabelDensity.lean).

A palette model for a finite set $Z$ is a jointly injective list of
labels $f_c:Z\to\Sigma$ ($1\le c\le r$) satisfying
$$
 \#\{(f_c(x),f_c(y)): x,y\in Z,\ x-y=a,\ f_c(x)\ne f_c(y)\}\le g
$$
for every $c$ and signed gap $a$. The alphabet need not be a group.
Repeated copies of the same pair cost nothing extra. Pairs of identical
letters do not count at all. The case $r=1$ essentially bounds the
nonzero difference multiplicities. Already for $r=2$, Cartesian
products of two Sidon sets can repeat a difference arbitrarily often:
fix one pair in the first factor and take identical letters in the
second. This distinction prevents a direct appeal to the classical
one-dimensional Sidon argument.
[Definition and the separated-pair bound](../Erdos749/LabelModel.lean).

## 1. Applications and limits

* **Products.** An injective map of $Z$ to a product of $r$ Sidon sets
  which preserves all equations $x+y=z+w$ gives a palette with $g=1$.
  Indeed, for each fixed gap the difference of each pair of labels is
  fixed. Every nonzero difference in a Sidon set has at most one
  presentation. More generally, $t$ possible difference values and
  at most $v$ presentations per nonzero value give $g=tv$.
  [`product` and `carried`](../Erdos749/LabelProduct.lean).
* **Changing coordinates.** Any subfamily is allowed, as is pulling
  back along an injective map preserving additive equations. The
  inverse need not preserve equations; order and absolute location are
  irrelevant. [`Model.pullback`](../Erdos749/LabelTransfer.lean).
* **Mixed radix.** Let $q_i\ge1$, $Q_i=\prod_{j<i}q_j$ and
  $Z\subset[0,Q_r)$. At a fixed positive gap $a$, the difference of
  $\lfloor x/Q_i\rfloor$ is either $\lfloor a/Q_i\rfloor$ or one
  greater. Reduction modulo $q_i$ permits at most two signed differences
  per choice. Thus any pruning of a product of $r$ digit alphabets
  each with nonzero integer difference multiplicity $\le v$ has
  palette size at most $4v$. The digits may be correlated arbitrarily.
  [`digit_model`](../Erdos749/LabelDigits.lean).
* **Colored alphabets.** If the alphabet at each position is the union
  of $t$ integer Sidon sets, first cover by $t^r$ choices of colors.
  This step is essential: a union of two translates can have a very
  frequent difference. Every prefix may now be covered by $d$ such
  pruned products or their pullbacks. [`colors_zero`](../Erdos749/LabelPruning.lean).
  In particular the [three-slope construction](CONSTRUCTIONS.md) uses
  at most six Sidon pieces per coordinate: three curves
  $(au^2\bmod p)+2pu$ and their $+p$ translates. The cap-two proof
  is [`trace_bound`](../Erdos749/LowDigit.lean).
  Primes and slopes may vary with the position and the cutoff.
  [`slopeCopy.cover`](../Erdos749/LabelSlope.lean) and
  [`slopes_zero`](../Erdos749/LabelPruning.lean).

The restriction is **fixed** $d,r,g$ (respectively $d,r,t$).
It does not cover an increasing number of coordinates, or arbitrary
changes of an alphabet depending on previously chosen digits. Nor is
there a known argument here that all bounded-sum sets have such labels.
Even covering by finitely many Sidon sets is a serious extra condition;
see the counterexamples discussed by [Reiher, Rödl and Schacht,
Section 1](https://www.math.uni-hamburg.de/home/schacht/preprints/gSidon.pdf).
Those results about coloring are not claimed to answer the palette
question.

## 2. A uniform finite theorem

For a fixed $s\ge0$ call $i$ **hot** if
$$
 4^i\le4^s |Z\cap[0,16^i)|.
$$
For each positive integer $b$ there is an explicit $E_r=E(g,r,s,b)$,
independent of the finite model, such that in **every** $[a,a+N)$
$$
 b\,\#\{\text{hot }i\in[a,a+N)\} \le N+E_r.                          \tag{2}
$$
Thus the upper Banach frequency of square-root peaks is zero,
not just the lower limit of their heights.
[`frequency`](../Erdos749/LabelFrequency.lean).

**Disjoint witnesses.** For each level trim the prefix to
$\min(\lfloor4^i/4^s\rfloor,|Z\cap[0,16^i)|)$ elements and remove
all earlier trims. The resulting $F_i$ are disjoint. Since
$\sum_{j<i}4^j<4^i/3$, a hot $i\ge s$ has
$$
    4^i/(2\cdot4^s)\le |F_i|\le4^i .
$$
No upper bound on the untrimmed counts is needed.
[`fresh_lower`](../Erdos749/LabelFresh.lean).

**A single projection controls every fiber.** For each coordinate $c$
erase it and retain the least integer in $Z$ for each remaining label
vector. The result $Z_c$ has a model with $r-1$ labels and the same
palette bound. Every fiber of the removed letter inside a prefix
injects into the **same prefix** of $Z_c$: the remaining vectors are
distinct and replacing a point by its representative never moves it
right. This handles different large fibers at every level without
a union bound over the alphabet.
[`Model.slice` and `Model.aligned`](../Erdos749/LabelShadow.lean).

**Short gaps.** Fix a block $[j,j+T)$ of levels and put $D=16^j$.
Partition $[0,16^i)$ into $16^i/D$ bins of length $D$. By
Cauchy–Schwarz a hot $i\ge s$ supplies at least $D/(4\cdot16^s)$
ordered pairs from $F_i$ in the same bin, at first including diagonals.
If all $Z_c$ are cold at the weaker threshold $t=8\cdot16^s r\,16^T$,
the number of pairs sharing **any** label is at most
$$
 \sum_c |F_i|\, |Z_c\cap[0,16^i)|\le r16^i/4^t\le D/(8\cdot16^s).
$$
Hence at least $D/(8\cdot16^s)$ pairs differ in every coordinate.
For each signed gap of magnitude $<D$ there are at most $g^r$ such
pairs by joint injectivity. Sum over the disjoint $F_i$ to see that
at most $Q=16\cdot16^s g^r$ levels in the block can be hot with every
projection cold. **The bound $Q$ is independent of $T$.**
[Bin count](../Erdos749/LabelBucket.lean) ·
[Subtracting aligned pairs](../Erdos749/LabelApart.lean) ·
[`Model.block`](../Erdos749/LabelBlock.lean).

**Induction.** Take $T=2bQ+1$. The levels just bounded cost at most
$(N+T)/(2b)$ after partitioning into blocks. Every other hot level
with $i\ge s$ is hot at threshold $t$ in one of the $r$ projections.
Invoke (2) for each with $b'=2br$. The following loose recursion
suffices:
$$
 E(g,0,s,b)=b(s+1),\qquad
 E(g,r,s,b)=bs+T+E(g,r-1,t,2br)\quad(r>0).
$$
For $r=0$ joint injectivity allows at most one point. No asymptotic
interpretation of this large error is necessary.

## 3. From moving covers to (1)

Cover the prefix up to $16^{a+N}$ once and use that cover for the
entire window. A hot level forces one component hot at threshold $s+d$,
since $d<4^d$. Applying (2) with $b(d+1)$ gives error
$E(g,r,s+d,b(d+1))$. [`sparse_peaks`](../Erdos749/LabelCover.lean).

The harmonic mass on $[16^i-1,16^{i+1}-1)$ is at most $16$, and
at most $16/16^s$ when the next level is cold, by counting ordered
input pairs. First take $s$ large, then the allowed frequency of hot
levels small. The resulting linear coefficient can be arbitrarily
small. Rounding the two endpoints to geometric levels costs a constant.
This proves (1); the zero lower natural density follows by partial
summation, not a claim that the upper natural density vanishes.
[`uniform_run`](../Erdos749/LabelHarmonic.lean).
