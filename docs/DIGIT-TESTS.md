# Digit tests for large mixed representation counts

**Result.** Write $r_{D,B}(n)=|(n-D)\cap B|$,
$r_B=r_{B,B}$, and $B(X)=|B\cap[0,X)|$. There is **one** set $D$
with ordered self cap four, and with $(D+D)(X)\ge X/8$ for arbitrarily
large $X$, having the following property simultaneously for all
integers $k\ge1$ and all rational numbers $\beta$ with
$$
          \beta>\frac{1-3^{-k}}2.
$$
There exists $C=C(k,\beta)>0$ such that **every** $B$ satisfying
$$
       r_B<2^{k+1},\qquad B(X)\gg X^\beta\quad\text{for all large }X
$$
has arbitrarily large $n$ with
$$
             r_{D,B}(n)\ \ge\ \frac1C\,\frac{\log n}{\log\log n}.     \tag{1}
$$
Neither $C$ nor $D$ depends on the implicit constant in the growth
hypothesis. This holds residually in every space of sets with ordered
cap $c\ge4$, as defined in [GENERIC.md](GENERIC.md).
[Lean: `residual` and `at_four`](../Erdos749/FlagCombined.lean) ·
[`above_threshold`](../Erdos749/FlagSignal.lean).

* For $k=1$ the condition is $\beta>1/3$. Thus the theorem applies,
  for example, to all Sidon sequences with counting function
  $X^{\sqrt2-1+o(1)}$, which are known to exist
  ([Ruzsa, and Cilleruelo's explicit construction](https://arxiv.org/abs/1209.0326)).
  The obstruction is not vacuous even if #749 turns out to be false.
  No external construction is used in the Lean proof.
* Positive lower density of $B+B$ gives $B(X)\gg\sqrt X$. For all
  such $B$ with $r_B<2^{k+1}$ one may take
  $C=32\cdot3^k(3^{k+1}+1)^k$ in (1). Without a cap on $B$,
  [the separate inequality](GENERIC.md) gives
  $r_{D,B}(n)>\sqrt{\log_2 n}/32$ infinitely often for this same $D$.
* Given $h,\varepsilon$, the high points of $D+D$ can instead be
  simultaneous near-full peaks on $h$ log-log scales with the larger
  fixed cap in [`near_full`](../Erdos749/FlagCombined.lean).
  Its lower density is zero.

This is a fixed-host, all-companions theorem, not an estimate about
a random $B$. The cost in (1) is paid by the **mixed** representation
function, not necessarily by either self-convolution.

## 1. A finite test that installs after any prefix

Fix integers $k,m\ge0$ and $L\ge2$. Put
$$
 \begin{aligned}
 e&=3^m,\quad a=e+1,\quad b=2e,\quad t=16L,\quad Q=t^b,\\
 E&=b(a+b)^k,\qquad J=a((a+b)^k-a^k),\\
 H&=t^E,\qquad R=3^k t^J,\qquad P=H^{8L}.
 \end{aligned}
$$

**Finite theorem.** Given any $F\subset[0,L)$ with $r_F\le c$ and
$c\ge4$, there exists $G\subset[0,P)$ with $r_G\le c$ and
$G\cap[0,L)=F$ such that:
$$
 \begin{gathered}
   T\subset[0,H),\quad r_T<2^{k+1},\quad |T|>R,\quad u+T\subset B\\
   \Longrightarrow\
   \exists n\in[u+H,u+P):\quad r_{G,B}(n)> L .                         \tag{2}
 \end{gathered}
$$
All $T,B,u$ are tested simultaneously; only the indicated subfamily
$T$ needs a cap. [`test` and `frozen`](../Erdos749/FlagUniversal.lean).

The smallness of $P$ relative to the mixed threshold is the main
point. At $m=k$ the trigger $R$ is strictly below square-root order.
In contrast, the unrestricted finite test of [TRAPS.md](TRAPS.md)
uses reach exponential in the **square** of the threshold. Restricting
to capped responses permits a polynomial-width window and hence
$L^{O_k(L)}$ reach.

## 2. Simultaneously testing every digit, without ignoring carries

Choose a prime $p$ with $t^e/4<p\le t^e/2$ by Bertrand's postulate.
Use the Sidon alphabet
$$
        V=\{2px+(a_0x^2\bmod p):0\le x<p\},\qquad a_0\ne0\bmod p.
$$
It has $p$ letters in $[0,Q/2)$ and gaps at least $p>L$.
In particular $2QL\le t^a|V|$.
[`alphabet`](../Erdos749/FlagAlphabet.lean).

Call $U$ a **slice at level $j$** if, with $r=Q^j$, there are a
number $z$ and an injective marking $v:U\to V$ satisfying
$$
              (x\bmod rQ)+r v(x)=z\qquad(x\in U).                      \tag{3}
$$
All lower digits are fixed modulo $r$; the $j$-th digits are all
different. Higher digits have **no restriction whatsoever**. This
freedom allows the detector to use one representative of each
occupied residue class, independently of all other choices.

* **Old versus new.** Distinct elements of $U$ are separated by at
  least $L$. Indeed a positive gap $d<L$ would give
  $rv(x)\equiv d+rv(x+d)\pmod{rQ}$. Both sides are below $rQ$,
  and equality is impossible by separation of the marks. So
  $F$ has mixed cap one against any reflected copy of $U$.
* **Different levels.** If $U$ is at level $i<j$ and $W$ at $j$,
  points of $W$ agree modulo $Q^{i+1}$ whereas points of $U$ are
  distinct modulo $Q^{i+1}$. A target fixes at most one pair.
* **Equal levels.** For a fixed sum $x+y$ with $x\in U,y\in W$,
  (3) determines $r(v(x)+v'(y))$ modulo $rQ$ and therefore exactly,
  since both marks are below $Q/2$. This gives at most two ordered
  marked pairs by the Sidon property. Injectivity recovers the lifted
  points. The statement includes $U=W$.

[Definition and gaps](../Erdos749/FlagSlice.lean) ·
[Same and different levels](../Erdos749/FlagAlign.lean) ·
[Reflections](../Erdos749/FlagReflect.lean).

## 3. Large capped responses necessarily contain a slice

Suppose $T$ has no slice of size $L+1$. Set
$P_j=|T\bmod Q^j|$. We claim
$$
                 P_{j+1}|V|\le 2QL P_j .                              \tag{4}
$$
Select one representative $x\in T$ per residue modulo $rQ$, where
$r=Q^j$. Group pairs $(x,v)$ by the integer $(x\bmod rQ)+rv$.
It has at most $P_j$ possible residues modulo $r$ and quotient below
$2Q$ on division by $r$. In each group the $x$'s and the $v$'s are
both distinct, so a group with more than $L$ pairs would give (3).
This proves (4). Inducting gives $P_j\le t^{aj}$ at every level.

The [finite projection bound](PROJECTIONS.md) now implies
$|T|\le 3^k t^J$ if $T\subset[0,H)$ and $r_T<2^{k+1}$.
That is precisely the contradiction needed for (2).
[Representatives](../Erdos749/FlagCover.lean) ·
[`growth` and `wide`](../Erdos749/FlagFootprint.lean).

## 4. Packing and the rate

Enumerate every $(L+1)$-element slice $U_i\subset[0,H)$, at all
levels together. With $A$ one more than their number, use the common
Sidon addresses from [TRAPS.md](TRAPS.md):
$$
    G=F\cup\bigcup_{1\le i<A}\left((2H+1)(i+2Ai^2)+H-U_i\right).
$$
All pairs of reflected slices have mixed cap two, since simultaneous
reflection preserves the number of solutions at a reflected target.
The old block is index zero. No different unordered index pairs can
contribute to the same target. This keeps the cap at $c$ and freezes
the old prefix. Since $A\le H^{L+2}$, all address centers are below
$16 H A^3\le H^{8L}$. If $U_i\subset T$, its center plus $u$ gives
the required hit. [`locate` and `includes`](../Erdos749/FlagScale.lean) ·
[General packing lemma](../Erdos749/TrapVault.lean).

For each $(k,m)$ and each threshold $j$, the requirement to contain
a finite test (2) with $L\ge j$ is open dense. As in
[GENERIC.md](GENERIC.md), the tests are preserved under enlarging
the host. A countable intersection gives simultaneous tests for
arbitrarily large $L$, without having to intersect over $B$.
[`generic_tests`](../Erdos749/FlagGeneric.lean).

To choose $m$, observe
$$
   \frac JE=\frac{1+3^{-m}}{2}
          \left(1-\left(\frac{e+1}{3e+1}\right)^k\right)
   \le \frac{1+3^{-m}}2(1-3^{-k}).
$$
If $\beta>(1-3^{-k})/2$, choose $m$ large enough that $J/E<\beta$.
For $\beta=1/2$ the choice $m=k$ already works. Thus $B(H)>R$
eventually, and we take $T=B\cap[0,H)$ and $u=0$ in (2).
For $L\ge16$ the resulting target with $w=r_{D,B}(n)>L$ satisfies
$$
             H\le n<H^{8L}\le w^{16Ew}.
$$
If $w<\log n$, take logarithms to get (1) with $C=16E$; otherwise
it is immediate for large $n$.
[Exponent choice](../Erdos749/FlagTuning.lean) ·
[Integer growth criterion](../Erdos749/FlagAbundant.lean) ·
[Real logarithms](../Erdos749/FlagSignal.lean).

**Independent small check.** [`digit_probe.py`](digit_probe.py)
tests 675 templates at three digit levels with random unconstrained
upper lifts, using $p=3,5,7$ and $Q=4p^2$. The observed same-level
and different-level mixed maxima are two and one; (4) is checked
using actual largest group sizes on both sparse products and random
sets. [Output](digit_probe.txt).
