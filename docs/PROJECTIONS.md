# Modular footprints and two kinds of digit deletion

**Result.** Suppose $A\subseteq\mathbb N_0$ has bounded ordered
representation count $r_A(n)=\#\{(x,y)\in A^2:x+y=n\}$.
For any integer $p\ge2$, either of the following closure rules, **by itself**,
forces
$$
      |A\cap[0,N)|=O_u(N^{1/u})\quad\text{for every integer }u>0,
      \qquad \overline d(A+A)=0:
$$

1. delete high digits: $x\in A\Rightarrow x\bmod p^j\in A$ for every $j$;
2. delete the lowest digit: $x\in A\Rightarrow\lfloor x/p\rfloor\in A$.

These rules need not hold together. No independence of digit choices,
bounded automaton, or prime characteristic is assumed.
The [affine theorem](AFFINE.md) gives a much broader version of the
second assertion. The first is a consequence of a power-saving estimate
on arbitrary modular footprints, below. The [rank theorem](RANK.md)
is another, distinct obstruction: a sparse projection hypothesis is not
a bound on transition rank and vice versa.

All Lean references here are in `Erdos749.Projection`. The ordered cap
can be written $r_A<2^{k+1}$ with $k$ a fixed nonnegative integer. The
eventual big-O condition in #749 implies such a bound on the entire
half-line by increasing the constant at finitely many indices.

## 1. Splitting the cap, not requiring unique differences

Write $P_q(F)$ for the number of residues occupied by $F$ modulo $q$.
For a finite set $F$, let
$$
 b_k(F)=\max\{|G|:G\subseteq F,\ \sup_n r_G(n)<2^{k+1}\}.
$$
If $F\subset[0,qT)$, $q>0$ and $r_F<2^{k+2}$, then
$$
                      |F|\le P_q(F)+2T b_k(F).                     \tag{1}
$$
Keep the greatest element in each occupied residue. Every other element
$x$ has $x+d\in F$ with $d$ one of at most $T$ positive multiples of $q$.
For each fixed $d$ split those lower endpoints by the parity of
$\lfloor x/d\rfloor$. Within either class $L$, the sets $L$ and $L+d$
are disjoint. Shifting either member of an ordered representation by $d$
gives $2r_L(n)\le r_F(n+d)$. Thus $|L|\le b_k(F)$.
This avoids assuming that $F-F$ has bounded multiplicity, which does not
follow from the sum cap.
[`links_cap` and `projection_split`](../Erdos749/ProjectionSplit.lean).

A parallel estimate holds if $F\subseteq S+U$:
$$
                        |F|\le |S|+2|U|^2 b_k(F).                   \tag{2}
$$
Choose one representation per point and charge all but the largest per
base label $s\in S$ to differences between elements of $U$. This argument
works even with rational labels as long as $F$ is integral.
[`translate_split`](../Erdos749/TranslateSplit.lean),
[`rational_split`](../Erdos749/RationalSplit.lean).

## 2. A strict power drop

For integers $a\ge0$, $b,D>0$, set $\alpha=a/b$. Suppose
$P_{p^{bj}}(F)\le Dp^{aj}$ for all $j\ge0$. If
$F\subset[0,p^{b(a+b)^k s})$ and $r_F<2^{k+1}$, then
$$
             |F|\le3^kD\,p^{a((a+b)^k-a^k)s}.                    \tag{3}
$$
In exponent notation this replaces $\alpha$ by
$$
              \Phi_k(\alpha)=\alpha
                 \left(1-\left(\frac{\alpha}{1+\alpha}\right)^k\right).
$$
Indeed, the bound is immediate for $k=0$ since $|F|\le1$. For the step
from $k$ to $k+1$ take $j=((a+b)^{k+1}-a^{k+1})s$,
$q=p^{bj}$ and $T=p^{b a^{k+1}s}$. The first term of (1) is at most
$Dp^{aj}$. Every $G\subseteq F$ inherits the footprint bound; use (3)
with $s'=(a+b)s$ to estimate $b_k(F)$. The exponent in $T b_k(F)$ is
also $aj$, since
$$
  b a^{k+1} + a((a+b)^k-a^k)(a+b)=a((a+b)^{k+1}-a^{k+1}).
$$
This proves (3). The proof only needs the indicated $k$ moduli.
[`finite_projection`](../Erdos749/ProjectionGrowth.lean).

If the footprint bound holds for the **entire** $A$, apply (3) to
prefixes and round up to the next admissible power of $p$. In particular,
if $2\Phi_k(\alpha)<1$, the sumset has zero upper natural density,
since its prefix count is at most the square of that of $A$.
One choice strictly above the square-root threshold is
$$
                  a=3^k+1,\qquad b=2\cdot3^k .
$$
Here $a+b\le3a$ and $(a+b)^k<a^{k+1}$, giving the strict gap.
Equivalently, positive **upper** sumset density forces
$P_{p^{bj}}(A)/p^{aj}$ to be unbounded, in **every** fixed base.
[`critical_gap`](../Erdos749/ProjectionGrowth.lean),
[`density_zero` and `residue_obstruction`](../Erdos749/ProjectionDensity.lean).

## 3. When the saving iterates

Let $A(N)=|A\cap[0,N)|$. A sufficient condition for subpower growth is
the count comparison
$$
                        P_{p^j}(A)\le D_0 A(p^j)\quad(j\ge0).      \tag{4}
$$
Start with the trivial footprint exponent $1$. By (3) at the next
sequence of moduli, (4) makes the improved exponent available as a new
**footprint** exponent, not merely a bound on size. While
$\alpha>1/u$, the multiplier $\Phi_k(\alpha)/\alpha$ is at most
$1-(u+1)^{-k}<1$. Finitely many iterations therefore give an exponent
at most $1/u$. Interpolation costs only a constant. Removing high digits
is exactly the special case $D_0=1$, since all elements of the prefix
are already distinct residues.
[`any_power`](../Erdos749/ProjectionBoot.lean),
[`comparable_subpower`, `truncation_zero`](../Erdos749/ProjectionTruncation.lean).

For deletion of the low digit, the prefixes $Z_j=A\cap[0,p^j)$ satisfy
$Z_{j+1}\subseteq pZ_j+[0,p)$. More generally allow
$Z_{j+1}\subseteq m_j Z_j+U_j$ with arbitrary nonnegative integer $m_j$
and $|U_j|\le R$. Over $r$ steps this is still a single dilation and at
most $R^r$ shifts. Instead of (1) use (2), and run the same exponent
iteration with base $R^2$ in place of $p$ to absorb the squared shift
count. Thus for every $u>0$, $|Z_n|^u\le B_u(R^2)^n$ if every $Z_n$
obeys the cap. This requires neither nesting nor a bound on the coordinates
of $Z_n$. For prefix hierarchies it gives the second digit-deletion claim.
[`branch_subexponential`](../Erdos749/BranchGrowth.lean),
[`hierarchy_subpower`, `division_zero`](../Erdos749/BranchDigit.lean).

## 4. Robust version for a fixed finite menu of slopes

For finite $L\subset\mathbb N_0$ and fixed $R$, let one step cover
$Z_{n+1}$ by
$$
      m_n L Z_n+U_n
          =\{m_n\ell x+t:\ell\in L,\ x\in Z_n,\ t\in U_n\},
                    \qquad |U_n|\le R,
$$
except for an allowed number of points. The common multiplier $m_n$
and all shifts may vary arbitrarily. No bounded height assumption on
the sets, the multipliers or the shifts is used here.

For every $\theta>1$ and fixed cap, some **constant** $\delta>0$ has the
following property. If at most $\delta |Z_{n+1}|$ points are exceptions
at each sufficiently late step, then $|Z_n|=O(\theta^n)$.
Consequently, for prefixes, even a small **fixed** relative error
depending on $p,L,R$ and the cap is enough to force
$\overline d(A+A)=0$. This strengthens the vanishing-error condition
for fully arbitrary affine maps in the fixed-menu setting.

Here is the quantitative mechanism. Over $r$ steps there are at most
$(r+1)^{|L|}$ slopes after factoring out the common multiplier (record
the usage counts), at most $(R|L|)^r$ possible shifts, and at most
$(R|L|+1)^r E$ erroneous descendants if errors at each step are at most
$E$. Given $\varepsilon>0$, a fixed horizon $s$ and constant $d>0$
suffice to ensure $|Z_n|\le\varepsilon M$ whenever
$n\ge s$, $M\ge\theta^s$, $|Z_{n-j}|\theta^j\le M$ for $1\le j\le s$,
and each of these steps has at most $dM$ errors. Induct on the cap.
Choose $r$ so $(r+1)^{|L|}\le(\varepsilon/3)\theta^r$ and use (2)
on the final level after dropping exceptional descendants. The past
mass now pays for the base labels. Use the preceding cap bound at this
same final level with accuracy $\varepsilon/(3(2(R|L|)^{2r}+1))$ to
pay for repeated labels. Enlarge $s$ and decrease $d$ to meet both
requirements and the error budget. The base case costs one point.

Take $\varepsilon=1/2$ and $\delta=d$. In a strong induction trying
to bound $|Z_n|\le B\theta^n$, a first failure would satisfy these
hypotheses with $M=|Z_n|$, provided $B\ge1$ covers the initial levels.
That would give $M\le M/2$, a contradiction.
[`Slopes`](../Erdos749/Slopes.lean),
[`ApproxBranch`](../Erdos749/ApproxBranch.lean),
[`finite_window`](../Erdos749/BranchWindow.lean),
[`relative_rate`](../Erdos749/BranchInnovation.lean),
[`relative_zero`](../Erdos749/BranchDensity.lean).

The [finite probe](projection_probe.py) with [recorded output](projection_probe.txt)
checks the splitting inequality and small digit examples. Its enumerations
are not used to establish the constants or the asymptotic claims.

## 5. Even arbitrarily sparse small footprints are excluded

There is a complementary result with **no assumption about the spacing
or divisibility** of the moduli. Let
$$
 H_A(t)=\min_{q\ge\max(1,t)} |A\bmod q|.
$$
If the ordered cap is $C$ and $d=\overline d(A+A)>0$, then
$$
 \sum_{i\ge0}\frac{4^i}{H_A(4^i)^2}\le\frac{48C}d,\qquad
 \sum_{t\ge1}\frac1{H_A(t)^2}<\infty,\qquad
 \lim_{q\to\infty}\frac{|A\bmod q|}{\sqrt q}=\infty.               \tag{5}
$$
In particular, $|A\bmod q|\le K\sqrt q$ at **infinitely many** moduli,
even superexponentially separated, forces zero upper sumset density.
This is different from the fixed-base power saving of Section 2.
[`toll_budget`](../Erdos749/FootprintUpper.lean),
[`envelope_summable` and `residue_summable`](../Erdos749/FootprintSeries.lean),
[`residue_escape` and `sparse_moduli_zero`](../Erdos749/FootprintEscape.lean).

Here is the finite form. Let $F\subset[0,4^m)$, and choose, independently at
each $i=0,\ldots,m$, a subset $P_i\subseteq F$ and **any** integer
$q_i\ge4^i$. Write $B_i\ge|P_i\bmod q_i|$ and take $0/0=0$.
Then, with $E(F)=\sum_s r_F(s)^2$,
$$
 \sum_{i=0}^m \frac{4^i |P_i|^4}{B_i^2}\le 6\cdot4^m E(F).        \tag{6}
$$
Indeed, the number of ordered pairs in $P_i$ congruent modulo $q_i$
is at least $|P_i|^2/B_i$. All their differences lie among at most
$2\cdot4^{m-i}$ multiples of $q_i$. Test the difference multiplicity
of $F$ on these sets in reverse order using the
[frame estimate](../Erdos749/Frame.lean) from the
[rank argument](RANK.md); its squared norm is $E(F)$ by exchanging
the second and fourth variables. This proves (6).
[`band_frame`](../Erdos749/FootprintBand.lean) and
[`footprint_budget`](../Erdos749/FootprintBudget.lean).

For instance, if $r_F\le C$ and $|F|^2\ge d_0\,4^m$, at most
$6C/(d_0\alpha^4)$ of the bands can each capture $\alpha|F|$ points
in $2^i$ classes modulo some $q_i\ge4^i$. Both the captured points and
the modulus may change from band to band.
[`many_footprints`](../Erdos749/FootprintMass.lean).

For (5) take $F=P_i=A\cap[0,4^m)$ and minimizing moduli. By positive
upper density there are arbitrarily large $N$ with $|A\cap[0,N)|^2>dN/2$.
Round up to $4^m\le4N$ and use $E(F)\le C|F|^2$ in (6). This proves the
first bound on every finite partial sum. The second follows by grouping
integers in $[4^i,4^{i+1})$, and the third from the vanishing terms
of the first series and $H_A(4^i)\le |A\bmod q|$ in that band.
