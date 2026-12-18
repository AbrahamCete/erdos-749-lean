# Erdős Problem 749 — Literature, Freshness, and Full-Close Attack Audit

Audit date: 2026-12-18 (UTC; live fetches made around 10:40–11:10 UTC).
Target: `∀ ε > 0, ∃ A : Set ℕ, 1 - ε ≤ lowerDensity (A + A) ∧ 1_A * 1_A(n) ≪ε 1`.

**Bottom line.** The lower-density problem #749 is still open as of 2026-12-18. The April 2026 notes of Aron Bhalla resolve the **upper-density** variant (`d̄(A+A) ≥ 1-ε`, `r_A(n) ≤ 144k+72`) and a **two-scale** toy problem (`M₁ ≍ M₂/log log M₂`), but neither controls the lower density of `A+A` nor every prefix of the construction. No arXiv, Zenodo (Zenodo search endpoint returned HTTP 403 from this network), Hexagon, GitHub, or tracker source found in this audit proves or disproves the lower-density statement. The strongest late-2026 related result is the AI-generated, human-unchecked Hexagon preprint `hexagon:2612.00888v1` (4 December 2026), which proves for every sufficiently large `n` that `1 ≤ r_S(n) ≤ C log n/log log n` and `|S ∩ [1,x]| = O(√x)` (in particular `A+A` is cofinite and `r_A` is unbounded, so it does not solve #749). The main mathematical obstruction is precise: for `r_A(n) ≤ C`, counting forces `|A ∩ [1,N]| = Θ(√N)` at every scale; an upper-density packet reaches `1-ε` only on a sparse sequence of endpoints `X_j`, with gaps where the prefix lower density is at most about `1/2`; and filling every scale with bounded cross-scale collisions is not achieved by any existing method. A disproof of #749 would prove Erdős–Turán #28 (and in fact a uniform `ε₀ > 0` gap independent of `C`), while the stronger Erdős–Fuchs conjecture recorded by Pliego (2024) would give the stronger negative conclusion `d(A+A) = 0` for every `B₂[g]` set and hence rule out #749 with `ε₀ = 1`.

---

## 1. Live anti-swarm freshness check (2026-12-18)

### 1.1 Status summary

| Source | Observed state on 2026-12-18 |
|---|---|
| erdosproblems.com/749 | Statement open; page last edited 06 April 2026; 12 comments, 0 proof claims, 0 proof expositions. Additional text records Bhalla's upper-density resolution (PDF link), notes Erdős's uncertainty, Erdős–Sárközy belief in an upper-density bound depending on `C`, and link to #28. Current status reactions: "Currently working on: Aron, ogroth"; "Open to collaboration: Aron". |
| erdosproblems.com/forum/thread/749 | 12 comments total, captured verbatim in §4 below: Aron Bhalla (3), Terence Tao (3), Thomas Bloom (2), Nat Sothanaphan (2), plus nested replies counted; all 12 listed. Archived/read-only ("The ability to post new comments has been suspended."). |
| Formal Conjectures `FormalConjectures/ErdosProblems/749.lean` | `@[category research open, question, AMS 11]`, proof `sorry`. File commit `7db2ea3b91bfbd0ab620215163e6c488bbb916d5` (2026-10-14). Verbatim in §2. |
| erdosproblems.ai/problems/749 | Status `Open.`; "No claim settles this problem." Embedded repository record updated `2026-10-15T01:58:...Z`; no Bhalla string in the embedded record (the site status is stale relative to the Apr 2026 upper-density note, but it is a lower-density status record and remains open). |
| erdosproblems.ai/wiki/problems/additive_combinatorics/E0749 | Status open, updated Oct 15. Contains a short author-recorded assessment: Ruzsa second-moment bound does not give bounded generators; periodic lift fails because a residue class yields linear growth of representations. Quoted in §7. |
| erdosproblems.com/28 | Open; "$500" prize; statement: if `A ⊆ ℕ` has `A+A` containing all but finitely many integers then `limsup 1_A * 1_A(n) = ∞`; also records stronger conjectures `limsup r/log n > 0` and `|A ∩ [1,N]| ≫ √N` sufficient. No proof expositions; 5 comments; page last edited 06 April 2026. |
| erdosproblemaday.com/problem/749 | `OPEN`, database updated 2025-08-31; July 28, 2026 attempt marked `SKIPPED` because the site saw a listed worker/claim on erdosproblems.com; no mathematical attempt. |
| SciNet (`api.scinet.pub/p/daeb07d1-...`) | Open problem record posed 2026-07-14; acceptance criteria explicitly require lower-density resolution, no resolution recorded. |
| conjectures.io/problems/erdos749-erdos-749 | Open, $1,255 bounty, "Nobody has attempted this"; weekly log through week of 17 Dec 2026 shows nothing published. |
| Local `data/problems.yaml` snapshot | `number: "749"`, `informal_status: open` last update 2025-08-31, `formal_status: unformalized` (this field is stale: file formalized yes 2025-11-19), `forum.posts: 12`, tags additive combinatorics. Synced 2026-12-17, sha256 `a972636f...`. |
| arXiv API / web search | No paper claiming a solution of the lower-density problem. Key relevant 2026 items: Li–Zhang `arXiv:2605.30922` (improves Konstantoulas's upper-density constant to `7/32`); Pliego `arXiv:2405.04154` (2024, records Erdős–Fuchs `B₂[g]` conjecture); Kuang–Wang `arXiv:2607.16613`; Niu `arXiv:2607.11351`; Táfula `arXiv:2609.11848`; Yan `arXiv:2611.30890`. Hexagon `hexagon:2612.00888v1` (AI-generated, 4 Dec 2026) is the closest late-2026 construction; see §7. |
| Zenodo API | Direct API requests returned `403 Forbidden` ("unusual traffic") from this network. A Zenodo item `doi:10.5281/zenodo.22667324` (Y. Yang, fourth moments / dense representation levels, 8 Sep 2026) is cited by Hexagon but was not independently fetched. No Zenodo record claiming a #749 solution was visible in web search snippets. |
| lefttosolve2/open-math-agents | Two Lean reductions (`R1`, `R2`) restate the statement via `H2`/rational-grid bridge; no proof of the core. Not a solution. |

### 1.2 Source log

| UTC date | Source and query | Result | Effect on target |
|---|---|---|---|
| 2026-12-18 | `https://www.erdosproblems.com/749` | HTTP 200; page last edited 06 Apr 2026; Open; 12 comments; 0 proof claims. | Confirms current informal status and links the two Bhalla PDFs. |
| 2026-12-18 | `https://www.erdosproblems.com/forum/thread/749` | HTTP 200; full thread captured; 12 comments in two threads. | Exact source for §4. |
| 2026-12-18 | `https://www.erdosproblems.com/forum/thread/749/proof-claims` | HTTP 200; "No proof claims have been submitted yet." | No solution claim. |
| 2026-12-18 | `https://www.erdosproblems.com/history/749` | Revisions 2025-10-20 and 2026-04-06; Apr 6 edit added Bhalla upper-density sentence and "Additional thanks: Aron Bhalla". | Lower-density statement unchanged; upper-density note appended. |
| 2026-12-18 | `https://www.erdosproblems.com/28` | HTTP 200; open, $500. | Negative-route implication check. |
| 2026-12-18 | Raw Lean files via `raw.githubusercontent.com` | Fetched `749.lean`, `Density.lean`, `Convolution.lean`, `Asymptotics/Basic.lean`. | Exact formal target and definitions in §2. |
| 2026-12-18 | Google Drive IDs `1ygE9Gqiev9TsEsYZ1ZY5ba5ZS9mJOO6Y` and `1EaD7gTN0aLN-97JwATrUycpzg2bs6NZW` | HTTP 200 PDFs, 285,938 and 281,659 bytes; SHA-256 recorded in §5–§6. | Exact April 2026 constructions. |
| 2026-12-18 | `https://erdosproblems.ai/problems/749` and `/wiki/problems/additive_combinatorics/E0749` | Open; wiki assessment quotes on Ruzsa/periodic lifts. | Independent status check and secondary assessment (attributed to Plasma AI, not a proof source). |
| 2026-12-18 | `https://erdosproblemaday.com/problem/749` | Open; July 2026 working report skipped. | No hidden proof. |
| 2026-12-18 | `https://api.scinet.pub/p/daeb07d1-110c-4086-951b-7727c2d63d50` | Open; acceptance demands lower-density proof; entries through Jul 2026. | No proof. |
| 2026-12-18 | `https://conjectures.io/problems/erdos749-erdos-749` | Open; nothing published through week of 17 Dec 2026. | No proof. |
| 2026-12-18 | arXiv API queries for `"Erdos problem 749"`, `"lower density of" AND "A+A"`, `"Erdos-Turan" AND density`, `sumset AND bounded representation`, and IDs of 2026 hits | No arXiv paper on lower-density #749; Li–Zhang `2605.30922`, Pliego `2405.04154`, Kuang–Wang `2607.16613`, Táfula `2609.11848`, etc. returned. | Literature check in §7. |
| 2026-12-18 | Hexagon `2612.00888v1`, `2611.00758v1` and Hexagon source output | AI-generated, unrefereed preprints; `2612.00888` proves cofinite basis with `r_S(n) ≍≤ log n/loglog n`; does not solve #749. | Closest late-2026 quantitative advance and source of §8 attack comparison. |
| 2026-12-18 | Web search `Erdos problem 749 lower density`, `bounded representation sumset lower density`, etc. | Only aggregator pages (aiXiv, MathDB, SciNet, Sinapsi, erdosproblemaday, LeanGenius) and forum. aiXiv links its "partial" record to `aiXiv:2609.02597`, which is a 2 Sep 2026 arXiv paper on higher preprojective algebras, not a math.NT paper; this is an aggregator mislabeling, not evidence. | No solution found. |

---

## 2. Exact formal target and definitions

### 2.1 `FormalConjectures/ErdosProblems/749.lean` (verbatim)

Source: `https://raw.githubusercontent.com/google-deepmind/formal-conjectures/7db2ea3b91bfbd0ab620215163e6c488bbb916d5/FormalConjectures/ErdosProblems/749.lean` (fetched 2026-12-18; SHA-256 `759785402e43afb01c36301e5b45dc51147f63867547e511c1181a748f343165`). File last touched 2026-10-14.

```lean
/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 749

*Reference:* [erdosproblems.com/749](https://www.erdosproblems.com/749)
-/

@[expose] public section

open Set Pointwise AdditiveCombinatorics

namespace Erdos749

/--
Let $\epsilon>0$. Does there exist $A\subseteq \mathbb{N}$
such that the lower density of $A+A$ is at least $1-\epsilon$
and yet $1_A\ast 1_A(n) \ll_\epsilon 1$ for all $n$?
-/
@[category research open, question, AMS 11]
theorem erdos_749 : ∀ ε > (0 : ℝ),
    ∃ A : Set ℕ, 1 - ε ≤ lowerDensity (A + A) ∧
    ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun n => (1: ℝ))) := by
  sorry


-- TODO(firsching): add a "similar question" for the upper density.
end Erdos749
```

### 2.2 `lowerDensity` and `upperDensity` (verbatim from `FormalConjecturesForMathlib/Data/Set/Density.lean`)

Source commit `c8dd64f723c3aa2a953011c6c951014694540432` (2026-10-10); raw SHA-256 `b4e4f4470637787e108fa7da1ba7d5f1ca4d6cc48e119d84b8a4eb9a80a8e98f`. The declaration used by `erdos_749` is `Set.lowerDensity` with default relative set `A = Set.univ`.

```lean
@[inline]
noncomputable abbrev partialDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) (b : β) : ℝ :=
  ((S ∩ A) ∩ Iio b).ncard / (A ∩ Iio b).ncard

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the upper
density of `S` (relative to a set `A`) to be the limsup of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def upperDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.limsup fun (b : β) ↦ S.partialDensity A b

/--
Given a set `S` in an order `β`, where all intervals bounded above are finite, we define the lower
density of `S` (relative to a set `A`) to be the liminf of the partial densities of `S`
(relative to `A`) for `b → ∞`.
-/
noncomputable def lowerDensity {β : Type*} [Preorder β] [LocallyFiniteOrderBot β]
    (S : Set β) (A : Set β := Set.univ) : ℝ :=
  atTop.liminf fun (b : β) ↦ S.partialDensity A b
```

Notes:
- For `β = ℕ`, `partialDensity S univ b = |S ∩ {0,1,…,b-1}| / b` (`Iio b = Finset.range b`); `lowerDensity` is the liminf of these prefix proportions. The default `A = univ` is used in `erdos_749`.
- `lowerDensity_nonneg` and `lowerDensity_le_one` are also provided in the same file.

### 2.3 `sumRep` (verbatim from `FormalConjecturesForMathlib/Combinatorics/Additive/Convolution.lean`)

Source commit `ee4aaef5655f8aa4a29d59391a822f398891a2b3` (2026-08-02); raw SHA-256 `c8faa99c2645b3a2abede7fb2bc354ffeb5b878c60a760e6b555cf79ba66fc65`.

```lean
namespace AdditiveCombinatorics

open Finset Set

variable {R : Type*} [Semiring R]

/-- The sum convolution of two functions `f, g : ℕ → R`, also known as the Cauchy product.
`(f ∗ g) n = ∑_{a+b=n} f(a)g(b)`. -/
def sumConv (f g : ℕ → R) (n : ℕ) : R := ∑ p ∈ antidiagonal n, f p.1 * g p.2

infixl:70 " ∗ " => sumConv

/-- The number of sum representations is the sum convolution of `A`'s indicator
function with itself: $1_A\ast 1_A(n)$. -/
noncomputable def sumRep (A : Set ℕ) : ℕ → ℕ := (𝟙_A ∗ 𝟙_A)

open scoped Classical in
@[simp]
lemma sumRep_def (A : Set ℕ) (n : ℕ) :
    sumRep A n = ((antidiagonal n).filter (fun (p : ℕ × ℕ) ↦ p.1 ∈ A ∧ p.2 ∈ A)).card := by
  simp only [sumRep, sumConv, indicatorOne, indicator, mul_ite, mul_one, mul_zero]
  push_cast [← ite_and, card_filter, and_comm]
  congr!
```

Thus `sumRep A n` is the **ordered** count `#{(a,b) ∈ A × A : a+b=n}`, including diagonal pairs once and off-diagonal pairs twice. This matches the informal `1_A * 1_A(n)` in Bhalla's notes.

### 2.4 `≪` notation

From `FormalConjecturesForMathlib/Analysis/Asymptotics/Basic.lean`:

```lean
notation f " ≫ " g => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)
notation g " ≪ " f => Asymptotics.IsBigO Filter.atTop (g : ℕ → ℝ) (f : ℕ → ℝ)
```

So `((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun n => (1 : ℝ)))` is `IsBigO atTop (fun _ => 1) (fun n => (sumRep A n : ℝ))`, i.e., `∃ C, ∀ᶠ n, (sumRep A n : ℝ) ≤ C * 1`. Combined with the natural-valued `sumRep`, this is equivalent to a uniform finite bound `∃ C : ℕ, ∀ n, sumRep A n ≤ C` (finite initial modifications are absorbed into `C`).

### 2.5 Formalization/drafting caveats

- The informal page says `1_A * 1_A(n) ≪_ε 1 for all n`; the Lean statement uses `IsBigO atTop`, i.e., an eventual bound, not literally all `n`. Since `sumRep A n` is finite for each `n`, an eventual bound by `C` yields a bound for all `n` by increasing `C` to `max` over the finitely many exception values. This is a harmless bridge but should be recorded in a final proof.
- Erdős's original wording (recorded by the erdosproblems.ai library card for `Er94b`, Problem 1.3, pp. 262–263) asks for `g_A(x) > (1-ε)x` **for all** `x` in the stronger version, while the site/Lean formulation uses `liminf` lower density `≥ 1-ε` (eventual prefix lower bound). Finite initial changes of `A` alter only finitely many sums and can be absorbed; however, converting `liminf ≥ 1-ε` to `g_A(x) > (1-ε')x` for all large `x` for every `ε' > ε` is immediate, so the two formulations are equivalent up to replacing `ε` by `ε/2` (and finite modifications); this should be stated in a formal comparison if needed.

---

## 3. Exact extraction of erdosproblems.com/749

Fetched 2026-12-18 with `User-Agent: Mozilla/5.0`, HTTP 200. Page last edited **06 April 2026**.

Problem statement (as displayed; LaTeX in page source):

> Let $\epsilon>0$. Does there exist $A\subseteq \mathbb{N}$ such that the lower density of $A+A$ is at least $1-\epsilon$ and yet $1_A\ast 1_A(n) \ll_\epsilon 1$ for all $n$?

Reference tag: `#749: [Er94b,p.263]`; tag `additive combinatorics`.

Additional text on the page (verbatim):

> It is unclear from [Er94b] whether Erdős believed the answer to this should be yes or no. He also asked a similar question for upper density, for which he seemed more certain the answer should be yes.
>
> He wrote that both he and Sárközy believed that if $1_A\ast 1-A(n)\leq C$ for all $n$ then the upper density of $A+A$ is at most $1-\epsilon_C$, where $\epsilon_C>0$ may depend on $C$.
>
> The upper density variant has been [resolved by Bhalla](https://drive.google.com/file/d/1ygE9Gqiev9TsEsYZ1ZY5ba5ZS9mJOO6Y/view), with the assistance of GPT 5.4. Bhalla constructs, for any $\epsilon>0$, a set $A$ for which the upper density of $A+A$ is at least $1-\epsilon$ and yet $1_A\ast 1_A(n)\ll \epsilon^{-1}$ for all $n$.
>
> See also [28](https://www.erdosproblems.com/28).

(Page typo `1_A*1-A(n)` is in the source; it presumably means `1_A*1_{-A}(n)` or `1_A*1_A(n)`. The wiki/provenance card for the page also records that Erdős and Sárközy believed a bound depending on `C`, not a fixed `ε₀`.)

Other page metadata:
- "Additional thanks to: Aron Bhalla".
- Proof expositions: `0`; comments: `12`; proof claims: `0`.
- Reactions: Likes none; Open to collaboration: `Aron`; Currently working on: `Aron`, `ogroth`.
- Last edited 06 April 2026; history shows 2025-10-20 → 2026-04-06 edit adding the Bhalla sentence and "Additional thanks".
- Citation recommended by site: `T. F. Bloom, Erdős Problem #749, https://www.erdosproblems.com/749, accessed 2026-12-18`.

---

## 4. Complete verbatim extraction of the 12 forum comments

Thread URL: `https://www.erdosproblems.com/forum/thread/749` (also `/forum/discuss/749`), fetched 2026-12-18, HTTP 200, 67,376 bytes, SHA-256 `2efe323c2837d66b308fce73c3ab7f85fe6265b03300cec1fe232873ac739ff0`.

There are two top-level threads, with nested replies as shown. The site notes "The most recent comments are highlighted" and "The ability to post new comments has been suspended."

### Thread A (top-level post #5233)

**1. AronBhalla — 16:42 on 03 Apr 2026 (#5233)**:

> GPT 5.4 Thinking has located some relevant partial progress / nearby literature here:
>
> 1. Lower-density obstruction (Kiss–Sándor (2021)): for Sidon sets $A$, it is known that $d(A+A)=0$. This implies that $\underline d(A+A)=0$. So the problem is false in the strongest bounded-representation regime (essentially $1_A*1_A(n)\leq 2$, up to ordered/unordered normalisation).
>
> 2. Upper-density obstruction (Konstantoulas (2013)): if $\overline d(\mathbb N\setminus(A+A))<1/10$, then $1_A*1_A(n)>5$ for infinitely many $n$. Equivalently, if $1_A*1_A(n)\leq 5$ for all $n$, then $\overline d(A+A)\leq 9/10$. So one cannot get arbitrarily close to full upper density under the very small uniform bound $5$.
>
> 3. Nearby result (Ruzsa (1990)): Ruzsa constructed a basis $A\subseteq\mathbb N$ of order $2$ with representation function bounded in square mean: $\sum_{n\leq N}(1_A*1_A(n))^2=O(N)$. Since $A$ is a basis, $A+A$ has both lower and upper asymptotic density $1$. However, as this is an $L^2$-type result, this does not seem to bear directly on the $L ^ \infty$ question here.

**2. Thomas Bloom — 17:00 on 03 Apr 2026 (#5234, reply to #5233)**:

> Thanks - I was aware of 1 and 3, although I disagree that Ruzsa's result is strong positive evidence - there is a huge difference between $L^2$ and $L^\infty$ bounds; indeed, [28] says that for a genuine basis we cannot have $1_A\ast 1_A(n)\ll 1$.

**3. AronBhalla — 17:51 on 03 Apr 2026 (#5237, reply to #5234)**:

> Thanks. You are, of course, right; GPT overstated the relevance of Ruzsa’s result. I have softened my original comment.

**4. TerenceTao — 19:29 on 05 Apr 2026 (#5263, reply to #5233)**:

> One remark in this direction: there seems to be a qualitative difference between posing this question for $1_A * 1_A$ and for $1_A * 1_{-A}$, despite these two functions having identical $L^2$ norms. Indeed, the analogous question for $1_A * 1_{-A}$ is false, even if one removes the obvious degeneracy at the origin. Sketch of proof: if $A+A$ has large lower density but $1_A * 1_{-A}$ stays bounded away from the origin, then easy counting arguments show that $|A \cap [1,M]| \asymp \sqrt{M}$ for all large $M$, and thus $|A \cap [\varepsilon M, M]| \asymp \sqrt{M}$ for some small $\varepsilon$. A further Cauchy-Schwarz then shows that for any $M^{1/2} \lll R \lll M$, the number of pairs $a,a' \in A \cap [\varepsilon M,M]$ with $1 \leq |a-a'| \leq R$ is $\gg R$. Summing over about $\log R$ many choices of $M$ and using the pigeonhole principle, we conclude that $1_A * 1_{-A}$ attains a value of $\gg \log R$ somewhere in $[1,R]$, a contradiction.
>
> This also makes it less likely that finite field constructions can resolve these issues, as they are not all that great at distinguishing $1_A * 1_A$ from $1_A * 1_{-A}$. (For instance they can produce Sidon sets, for which both $1_A*1_A$ and $1_A*1_{-A}$ are as spread out as possible.)

### Thread B (top-level post #5249)

**5. AronBhalla — 23:47 on 04 Apr 2026 (#5249)**:

> I have been able to resolve the upper density analogue to this question with the assistance of GPT 5.4 Thinking. [View the PDF here](https://drive.google.com/file/d/1ygE9Gqiev9TsEsYZ1ZY5ba5ZS9mJOO6Y/view?usp=sharing)
>
> (The site has been updated to address this comment.)

**6. Nat Sothanaphan — 15:55 on 05 Apr 2026 (#5260, reply #5249)**:

> Congrats!
>
> I ran the standard [check](https://chatgpt.com/share/69d285cc-bef4-83a0-af16-3647c9eca786) which found no issues.

**7. TerenceTao — 16:55 on 05 Apr 2026 (#5261, reply #5249)**:

> Nice!  Here is my interpretation of the argument.  The main task is to solve the single scale problem: for a sequence of rapidly growing scales $M_j$, find finite sets $P_j$ in $[1,M_j]$ such that $P_j + P_j$ covers most of $[1,M_j]$ with bounded multiplicity.  The final set $A$ will be the union of the $P_j$; this gives large upper density to $A+A$ but doesn't control lower density.  To avoid the multiplicity from blowing up when combining the $P_j$ together, one also needs each $P_j$ to be somewhat well-separated; basically one needs each $P_j$ to have only bounded intersection with intervals of length $M_{j-1}$.
>
> One takes $M_j$ to be a moderately large multiple of $p_j^2$ for a large prime $p_j$.  Using a standard base $p_j$ type representation (actually it's more like base $2p_j$ to deal with some technical digit carry issues), one can reduce matters to a finite field analogue: find a subset $B$ of the finite plane ${\bf F}_{p_j}^2$ such that $B+B$ covers most of the plane with bounded multiplicity, and such that every horizontal line in the plane has bounded intersection with $B$.  But this can be accomplished by taking $B$ to be the union of a bounded number of parabolas (this is a fairly standard trick in Sidon set type constructions; the argument here cites inspiration from a construction of Liang, Zhang, and Zuo).
>
> In this construction, each scale $M_j$ behaves like the square of the previous scale $M_{j-1}$ (to avoid blowup in the multiplicity), so one only has quite a sparse set of scales for which one has good control on the density of the sumset.  It seems the lower density problem remains quite challenging; I don't see an easy way to modify this construction to get good sumset density control at all scales (rather than a very sparse set of scales) while simultaneously keeping the multiplicity bounded when combining contributions from multiple scales.  On the other hand, disproving the lower density version would also prove #28, which is a notorious open problem.
>
> EDIT: A toy problem for the lower density version would be to solve a "two scale" problem.  Suppose one has two scales $M_1 < M_2$ that are only slightly separated from each other, e.g., $M_1 = M_2 / \log \log M_2$.  The challenge is then to find finite sets $P_1 \subset [1,M_1]$, $P_2 \subset [1,M_2]$ such that
>
> - $P_1 + P_1$ has bounded multiplicity and occupies most of $[1,M_1]$;
> - $P_2 + P_2$ has bounded multiplicity and occupies most of $[1,M_2]$;
> - $P_1 + P_2$ also has bounded multiplicity.
>
> One can use separate finite field constructions, using separate primes $p_1,p_2$, to achieve Goal 1 and Goal 2... but the problem is Goal 3.  All known constructions would require the primes $p_1,p_2$ to be distinct from each other, and then there is no known way to "coordinate" the constructions to also achieve Goal 3 without assuming very wide separation between scales (e.g., $M_2 \gg M_1^2$).  (Randomization can help - for instance if $P_1 + P_1$ only covers a positive density fragment of $[1,M_1]$, one can beef it up to cover a lot more of $[1,M_1]$ by adding in various random translates of $P_1$ - but trying to use random constructions to ensure bounded multiplicity of $P_1+P_2$ runs into the standard problem of picking up some logarithmic losses due to tail events in the concentration of measure bounds.  Subrandom constructions are what are needed here.) In principle, if one can solve this toy problem (and various generalisations thereof) then there is a path to gluing everything together to get large lower density (or at least large density on a reasonably dense set of scales), but I doubt one can get a full solution to this problem without first addressing this toy problem.

**8. AronBhalla — 20:06 on 06 Apr 2026 (#5271, reply to #5261)**:

> I have solved a two-scale problem with assistance from GPT 5.4 Thinking. [View the PDF here](https://drive.google.com/file/d/1EaD7gTN0aLN-97JwATrUycpzg2bs6NZW/view?usp=sharing)

**9. Nat Sothanaphan — 20:42 on 06 Apr 2026 (#5272, reply to #5271)**:

> Congrats! Standard check found no issues. I think in general you have good work process as far as my limited checking is concerned, so keep that up.
>
> Some commentary from GPT-5.4 Thinking. The idea seems to be to "use one shared outer modulus...and hide the second scale inside an index packet". Nevertheless, this "may be hard to iterate...[as] it is not obvious how to repeat this many times".

**10. AronBhalla — 21:04 on 06 Apr 2026 (#5273, reply to #5272)**:

> Thank you for running both arguments through the check! I have some thoughts on how to progress with the problem, but I expect it may take some time to confirm whether they work.

**11. TerenceTao — 21:24 on 06 Apr 2026 (#5274, reply to #5272/#5273)**:

> I think I agree with this assessment.  Using the heuristic that a long interval $[1,MN]$ behaves (for this sort of additive problem) like a Cartesian product of $[1,M]$ and $[1,N]$, one can view two similar scales $[1,M_1]$, $[1,M_2]$ as the Cartesian product of two widely separated scales $[1,L_1]$, $[1,L_2]$ with some common scale $[1,N]$, and one can then take a "Cartesian product" of constructions that work for the two component scales to get something that works for the combined scales.  There are some technical issues due to "digit carrying" or "wraparound" ($[1,MN]$ is not *exactly* Freiman-isomorphic to $[1,M] \times [1,N]$) but this only causes some factor of 2 type losses in the constants, which is acceptable.
>
> So this does technically solve the two-scale problem, but not in a way that allows for iteration, as there is still a large prime $p$ that is common to the construction at both scales.  One still needs a way to gracefully transition from one prime to another as one keeps going up to larger scales without causing a large amount of collisions at the transition point.  This is hard to model by something concrete like the two-scale problem though.  Informally speaking one needs a construction where $P_1$ and $P_2$ are allowed to be fundamentally "different" at small scales, but this is hard to quantify rigorously. On the other hand the above constructions suggest that such transitions only have to occur relatively rarely - e.g., one such transition between one hyperdyadic scale $2^{2^j}$ and the next $2^{2^{j+1}}$.  Outside of such transitions one may be able to re-use blocks and get a lot of other scales covered "for free" without making the number of collisions noticeably worse.
>
> EDIT: One could try to re-use the same blocks (and same primes) indefinitely for arbitrarily large scales, but this would mean that eventually the construction would involve multi-level constructions where the number $k$ of levels is not something fixed like $1$ or $2$, but goes to infinity as the scale increases.  Because of all the issues with digit carrying, I think all the constants here are going to grow exponentially in $k$, so this is not going to be sustainable indefinitely.  The requirement that $1_A * 1_A$ stay bounded becomes quite challenging to satisfy when $A$ starts consisting of multiple components from multiple scales!
>
> SECOND EDIT: Here is perhaps a proposed second toy problem.  Instead of having two scales $M_1 < M_2$, have $K$ scales $M_1 < \dots < M_K$ where $M_k = M_1 (\log\log M_1)^k$ say, and $K$ is a medium-sized constant (and $M_1$ sufficiently large depending on $K$). The challenge is now to find $P_k \in [1,M_k]$ where $P_k + P_k$ occupies a decent fraction of $[1,M_k]$ (e.g., $\gg 1$ of this interval) with not just $1_{P_k} * 1_{P_k}$ bounded, but $1_{P_k} * 1_{P_{k'}} \ll 1$ for all $1 \leq k < k' \leq K$.  But here is the new twist: the implied constants need to be independent of $K$.  I could imagine iterating the previous construction to give something like this, but for which all the bounds grow exponentially in $K$.  But to get to the full upper density result I think one will need uniformity in $K$.
>
> One final note: if there is a power gap between scales, say $M_1 \leq M_2^{0.99}$, then standard probabilistic heuristics suggest that $1_{P_1} * 1_{P_2}$ will almost certainly be bounded.  (One may need to replace the parabolas in the finite field construction by higher degree curves to get enough randomization for the probabilistic argument to be rigorous).  So it is mostly about trying to understand the interaction of very close scales.

**12. Thomas Bloom — 07:42 on 06 Apr 2026 (#5266, reply to #5249)**:

> Great! This construction is similar to that in [Ruzsa's paper](https://link.springer.com/article/10.1007/BF01302934) (which I think is the origin for this kind of construction).
>
> Indeed, Ruzsa constructs, for infinitely many $N$ (namely those of the shape $3p^2$ where $(\frac{2}{p})=-1$), a set $A\subset [1,N]$ such that $A+A$ contains the interval $[\frac{2}{3}N,\frac{4}{3}N]$, and $1_A\ast 1_A(n)\leq 288$ for all $n$. (These blocks have some further nice properties, like small intersection with other intervals, which your proof exploits but Ruzsa's paper does not explicitly record.)
>
> To prove his $L^2$ bounded basis result Ruzsa then chooses a suitable lacunary increasing set of random shifts of such $A$; this gluing together of lacunary blocks is as in your construction. I suspect that this 'glue together random translates' trick would also be an alternative route to your upper density result.
>
> As Ruzsa remarks 'if [the interval in $A+A$] were at the beginning (that is, if we had $A+A\supset [0,cN]$), then we could combine these sets to form a basis with bounded $1_A\ast 1_A(n)$'.

---

## 5. Bhalla's April 2026 upper-density construction (exact reconstruction)

**Source.** Aron Bhalla, *On an Upper-Density Variant of an Erdős Problem*, 10-page PDF linked from forum comment #5249 (23:47, 04 Apr 2026). Google Drive file ID `1ygE9Gqiev9TsEsYZ1ZY5ba5ZS9mJOO6Y`; downloaded 2026-12-18; 285,938 bytes; SHA-256 `a9e5c6c43fd5c3de4d8a4ad8feb2e1fcb5212a49a1de63ab0aae25668ceee5e1`. No arXiv/peer-reviewed version found. The note credits "GPT 5.4 Thinking" and states proof checked in forum by Nat Sothanaphan using a ChatGPT "standard check" (not a formal proof).

### 5.1 Main theorem and exact constants

**Theorem 1.** For every `ε > 0` there exists `A ⊆ ℕ` such that
\[
\overline{d}(A+A) \ge 1-\varepsilon
\quad\text{and}\quad
r_A(n) := (1_A*1_A)(n) \ll_\varepsilon 1 \quad (\forall n\in\mathbb N).
\]
More concretely, for any integer `k ≥ 1` with `1/(2k) < ε`, the construction gives
\[
r_A(n) \le 144k+72 \qquad (\forall n\in\mathbb N),
\]
and the upper density is `≥ 1 - 1/(2k) > 1-ε`.

(Note: `r_A` here is the **ordered** representation function. All constants below are for the ordered count.)

### 5.2 Modular input (Section 1 of the note)

Let `p > 11` be prime. Choose a quadratic nonresidue `m (mod p)` such that
\[
m+1\not\equiv 0,\quad 3m+1\not\equiv 0,\quad m+3\not\equiv 0\pmod p.
\]
(Such `m` exists since `p>11` gives `(p-1)/2 > 5` nonresidues and there are at most three forbidden classes `-1, -1/3, -3`.) Put
\[
a:=m+1,\qquad b:=m(m+1),\qquad c:=2m,
\]
\[
Q_\lambda := \{(u,\lambda u^2): u\in \mathbb Z_p\}\subset \mathbb Z_p^2,\qquad
B := Q_a\cup Q_b\cup Q_c.
\]
Then:

- **Proposition 1.1(i).** For every `(x,y) ∈ Z_p^2`,
  \[
  1 \le \sigma_B(x,y) \le 18,
  \]
  where `σ_B(x,y)` is the number of ordered representations of `(x,y)` as a sum of two elements of `B`. (The note says Chen proved the stronger bound `≤ 16` for this `B`; the self-contained proof only needs `≤ 18`.)
  - Upper proof: for fixed `(λ,μ) ∈ {a,b,c}^2`, solving `u+v=x`, `λu²+μv²=y` gives a nondegenerate quadratic in `u` because `λ+μ ≠ 0` for all ordered pairs; hence `N_{λ,μ}(x,y) ≤ 2`. Sum over 9 ordered pairs gives `σ_B ≤ 18`.
  - Lower proof: `N_{a,b}(x,y) = 1 + χ(y-mx²)`, `N_{c,c}(x,y) = 1 - χ(y-mx²)`, because `m` is a nonresidue; sum is `2`; so at least one positive.
- **Proposition 1.1(ii).** Define
  \[
  A_1 := \{u+2pv : (u,v)\in B\} \subset \{0,\dots,2p^2-1\},
  \qquad
  A := A_1\cup(A_1+p)\subset \mathbb Z_{2p^2}.
  \]
  Then `A` is an additive basis modulo `m_p := 2p^2` (every residue modulo `2p^2` lies in `A+A mod 2p^2`). Proof writes any `n∈[0,2p^2)` as `c+2pd` with `c∈[p,3p-1]`, `-1≤d≤p-1`; uses `B+B=Z_p²` to get `(c,d)≡(u_1,v_1)+(u_2,v_2) (mod p)`; carry `s∈{0,1,2}` is absorbed by `0`,`p`, or `2p` shifts in `A_1∪(A_1+p)`.

### 5.3 The base block (Section 2)

View `A=A(p) ⊂ [0,m_p)` with `m_p=2p^2`. The note establishes three quantitative claims:

- **Claim 2.1.** For every integer `n`, `r_A(n) ≤ 72`.
  - `A_1` sums are exact integer sums equal to exact vector sums in `B+B` because `|(u_1+u_2)-(u_3+u_4)| < 2p` implies equality; thus `r_{A_1}(n) ≤ 18`. Since `A=A_1 ∪ (A_1+p)` and `A_1⊂[0,m_p-p-1]`, `A_1+p⊂[p,m_p-1]` with no modular wrap; four ordered sum types each contribute `≤18`, giving `72`.
- **Claim 2.2.** For every residue class `r (mod m_p)`, at least one of `r` and `r+m_p` belongs to `A+A` (as an exact integer sum). (Because `A` is a modular basis; any modular representation sums to a value in `[0,2m_p-2]` congruent to `r`, hence equal to `r` or `r+m_p` since `r+2m_p` is impossible except `r=0` and max `2m_p-2<2m_p`.)
- **Claim 2.3.** Every interval of length strictly less than `2p` meets `A` in at most `18` points.
  - Each `Q_λ` is a quadratic graph `v=λu²`; any horizontal line meets it in `≤2` points, so meets `B` in `≤6`. The map `(u,v)↦u+2pv` partitions `A_1` into `p` rows `R_v⊂[2pv,2pv+p-1]` of `≤6` points, and `A_1+p` into `p` rows `S_v⊂[2pv+p,2pv+2p-1]` of `≤6`; an interval of length `<2p` meets at most `3` consecutive rows, so `≤18`.

### 5.4 The finite `k`-packet (Section 3)

For `k≥1`, define
\[
Q(p):=\bigcup_{j=0}^{k-1}\bigl(A(p)+j\,m_p\bigr)\subset [0,k m_p).
\]
Then:

- **Claim 3.1.** `r_{Q(p)}(n) ≤ 144k` for all integers `n`.
  - Write `n=r+t m_p` with `0≤r<m_p`. By Claim 2.2, one or both of `r,r+m_p` is in `A+A`. For each such base sum `z`, the block indices `i,j∈{0,…,k-1}` must satisfy `i+j=t-(z-r)/m_p`, which has at most `k` ordered solutions `(i,j)`. Two choices of `z` and `r_A≤72` give `2·72·k=144k`.
- **Claim 3.2.** `Q(p)+Q(p)` misses at most `m_p` integers in `[0,2k m_p)`.
  - For each residue `r mod m_p`, choose `β_r∈{0,1}` with `r+β_r m_p∈A+A`. Since every `s∈{0,…,2k-2}` writes as `i+j` with `i,j∈{0,…,k-1}`, all `r+(β_r+s)m_p` lie in `Q+Q`; among the `2k` integers `r,r+m_p,…,r+(2k-1)m_p`, at most one is missed (first if `β_r=1`, last if `β_r=0`). Summing over `m_p` residues gives `≤m_p` misses.
- **Claim 3.3.** Every interval of length `<2p` meets `Q(p)` in at most `36` points.
  - Consecutive blocks `A(p)+j m_p` have length `m_p=2p^2≫2p`, so an interval of length `<2p` meets at most two adjacent blocks; each contributes `≤18`, total `≤36`.

### 5.5 Recursive infinite construction (Section 4)

Fix `ε>0` and choose `k≥1` with `1/(2k)<ε`. Set `F_0:=∅`, `M_0:=0`. Given `F_{j-1}⊂[1,M_{j-1}]`, choose a prime
\[
p_j > \max\!\left(11,\frac{M_{j-1}}{2}\right),
\]
define
\[
m_j:=2p_j^2,\qquad Q_j:=Q(p_j),\qquad x_j:=2M_{j-1}+1,\qquad P_j:=x_j+Q_j,
\]
\[
F_j:=F_{j-1}\cup P_j,\qquad M_j:=x_j+k m_j-1.
\]
Then `F_j⊂[1,M_j]`; define `A:=⋃_{j≥1} P_j`.

### 5.6 Representation bound (Section 5)

- **Claim 5.1.** For every integer `n`,
  \[
  r_A(n) \le 144k+72.
  \]
  Proof by induction on `j` for `F_j`. Because `x_j=2M_{j-1}+1`, every old sum from `F_{j-1}+F_{j-1}` is `≤2M_{j-1}`, whereas every sum involving `P_j` is `≥x_j+1>2M_{j-1}`. For `n≤2M_{j-1}`, old bound holds. For `n≥x_j+1`, old-old gives zero; `P_j+P_j` gives `≤144k`; mixed `F_{j-1}+P_j` and `P_j+F_{j-1}` each contribute `|P_j∩(n-F_{j-1})|`. Since `F_{j-1}⊂[1,M_{j-1}]`, `n-F_{j-1}` lies in an interval of length `≤M_{j-1}<2p_j`, and Claim 3.3 gives `≤36`; hence total `≤144k+36+36=144k+72`. Every fixed `n` sees only finitely many stages because `x_j→∞`.

### 5.7 Upper-density calculation (Section 6) and the lower-density gap

For each stage let
\[
X_j:=2x_j+2k m_j.
\]
Since `P_j=x_j+Q_j`,
\[
P_j+P_j = 2x_j+(Q_j+Q_j)\subset [2x_j,X_j),
\]
and Claim 3.2 says at least `(2k-1)m_j` integers of `[2x_j,X_j)` lie in `P_j+P_j`. Hence
\[
|(A+A)\cap[1,X_j)| \ge (2k-1)m_j.
\]
Because `p_j>M_{j-1}/2`, `m_j=2p_j^2 > M_{j-1}^2/2`, while `x_j=2M_{j-1}+1`; therefore `x_j/m_j→0` and
\[
\frac{|(A+A)\cap[1,X_j)|}{X_j}
\ge \frac{(2k-1)m_j}{2k m_j+2x_j}\longrightarrow 1-\frac{1}{2k}.
\]
Since `1/(2k)<ε`, `\overline d(A+A) ≥ 1-1/(2k) > 1-ε`.

**Explicit lower-density failure of this construction.** At `N_j:=2x_j-1 = 4M_{j-1}+1`, the newest packet contributes no sums at all (its smallest sum is `2x_j=N_j+1`), so every sum `≤N_j` comes from `F_{j-1}+F_{j-1}⊂[0,2M_{j-1}]`. Thus
\[
|(A+A)\cap[1,N_j]|\le 2M_{j-1} = \frac{N_j-1}{2},
\]
so `|(A+A)∩[1,N_j]|/N_j ≤ 1/2+o(1)` and the **lower density is at most `1/2`** (indeed at most the old prefix density, which is `<1/2` near these cutoffs for large `k`). This is the exact gap that must be repaired for #749. See §8.3–§8.6 for the repair strategies.

**Relation to Ruzsa (1990).** Thomas Bloom's comment #5266 identifies the single-block ingredient: Ruzsa proves for infinitely many `N=3p^2` with `(2/p)=-1` a set `A⊂[0,3p^2]` (or `[1,N]` in Tao's phrasing) with `|A|≤12p`, `A+A ⊃ [2N/3,4N/3]`, and `r_A(n)≤288` (and difference count `≤288` except at most 11 exceptions). Ruzsa's Theorem 2 glues random translates of these blocks into an `L²`-bounded basis; Remark 1.2 notes that if the covered interval were an initial segment `[0,cN]`, one could combine blocks into a basis with bounded `σ(n)`. Ruzsa's finite block does **not** give a bounded-`L∞` basis (that would contradict #28), and the initial-segment obstruction is exactly the lower-density issue.

---

## 6. Bhalla's April 2026 two-scale note (exact reconstruction)

**Source.** Aron Bhalla, *A note on a two-scale toy problem for the lower-density Erdős question*, 6-page PDF linked from forum comment #5271 (20:06, 06 Apr 2026). Google Drive file ID `1EaD7gTN0aLN-97JwATrUycpzg2bs6NZW`; downloaded 2026-12-18; 281,659 bytes; SHA-256 `deb22045c0250ee40e60b6d6b66ea46b4fe192c00429d50991080bb1539d4ca8`. Same provenance caveat (AI-assisted, forum-checked only).

### 6.1 Main theorem

**Theorem 1.** Fix `ε>0`. There exist a constant `C_ε` (indeed `C_ε ≪ ε^{-1}`) and arbitrarily large pairs `M_1<M_2` satisfying
\[
M_1 \asymp \frac{M_2}{\log\log M_2}
\]
together with finite sets `P_1⊂[0,M_1)`, `P_2⊂[0,M_2)` such that
\[
|[0,M_i)\setminus(P_i+P_i)| \le \varepsilon M_i \quad (i=1,2),
\]
and, for every integer `n`,
\[
r_{P_1}(n)\le C_\varepsilon,\quad r_{P_2}(n)\le C_\varepsilon,\quad r_{P_1,P_2}(n)\le C_\varepsilon.
\]
In fact `C_ε := 20736 k` with `k := ⌊2/ε⌋+1`.

### 6.2 Exact lemmas

- **Lemma 1 (base block input).** For every prime `p>11` there is `A(p)⊂[0,m_p)`, `m_p=2p²`, with
  1. `r_{A(p)}(n)≤72` for every integer `n`;
  2. for every residue class `r mod m_p`, at least one of `r,r+m_p` belongs to `A(p)+A(p)`.
  This is exactly Claims 2.1 and 2.2 of the upper-density note.
- **Lemma 2 (inner index sets).** Let `k≥1`, `q>11` prime, `B:=A(q)`, `n:=m_q=2q²`. Put
  \[
  I_1:=\{0,1,\ldots,k-1\},\qquad
  I_2:=\bigcup_{j=0}^{k-1}(B+j n)\subset[0,L),\quad L:=kn.
  \]
  Then for every integer `t`:
  1. `r_{I_1}(t)≤k`;
  2. `r_{I_2}(t)≤144k`;
  3. `r_{I_1,I_2}(t)≤k`;
  4. `I_2+I_2` misses at most `n` integers in `[0,L)`.
  Proofs: (1) each fixed `u∈I_1` has at most one partner; (2) same carry argument as Claim 3.1; (3) `|I_1|=k` and each `u` determines at most one `v=t-u`; (4) same residue-layer argument as Claim 3.2.
- **Lemma 3 (outer lifting).** Let `p>11` prime, `A:=A(p)`, `m:=m_p=2p²`. For finite `I,J⊂ℕ_0` define
  \[
  P(I):=\bigcup_{u\in I}(A+u m),\qquad P(J):=\bigcup_{v\in J}(A+v m).
  \]
  If `N=r+t m` with `0≤r<m`, then
  \[
  r_{P(I),P(J)}(N)\le 72\bigl(r_{I,J}(t)+r_{I,J}(t-1)\bigr),
  \]
  where `r_{I,J}(s):=0` for `s<0`.
  Proof: each translate `A+u m` lies in `[u m,(u+1)m)`, so decomposition is unambiguous; `a+a' = N-(u+v)m ∈ [0,2m-2]` and congruent to `r mod m`, hence is `r` or `r+m`; each has at most `72` ordered base representations by Lemma 1(1), and the index conditions are `u+v=t` or `t-1`.

### 6.3 Assembly

Choose `0<ε≤1` (monotone in `ε`), set `k:=⌊2/ε⌋+1` so `2/k<ε` and `k≤3/ε`. Choose primes `q>11` and `p>11`.
- Index model: `B:=A(q)`, `n:=m_q=2q²`, `I_1={0,…,k-1}`, `I_2=⋃_{j=0}^{k-1}(B+j n)⊂[0,L)`, `L:=kn`.
- Outer lift: `A:=A(p)`, `m:=m_p=2p²`, define `P_1:=P(I_1)`, `P_2:=P(I_2)`, `M_1:=k m`, `M_2:=L m=k n m`.
- Multiplicities from Lemma 3 and Lemma 2:
  \[
  r_{P_1}(N)\le 144k,\qquad
  r_{P_2}(N)\le 20736k,\qquad
  r_{P_1,P_2}(N)\le 144k.
  \]
- Coverage scale 1: for each residue `r mod m`, choose `β_r∈{0,1}` with `r+β_r m∈A+A`; since `I_1+I_1=[0,2k-2]`, for `t∈{0,…,k-1}` with `t≥β_r`, `r+t m∈P_1+P_1`. Thus among `k` integers `r,r+m,…,r+(k-1)m` at most one is missed; summing over `m` residues gives `|[0,M_1)\(P_1+P_1)|≤m=M_1/k<εM_1`.
- Coverage scale 2: by Lemma 2(4), `I_2+I_2` misses `≤n` integers in `[0,L)`; for each residue `r mod m`, `r+t m∈P_2+P_2` whenever `t-β_r∈I_2+I_2`; at most `n+1` misses per residue (boundary `t=0, β_r=1`), so total `≤m(n+1)`. Ratio:
  \[
  \frac{|[0,M_2)\setminus(P_2+P_2)|}{M_2}\le \frac{m(n+1)}{kn m}=\frac{1}{k}+\frac{1}{kn}<\frac{2}{k}<\varepsilon.
  \]
- Scale relation: `M_2/M_1 = L/k = n =2q²`. Choose `q` arbitrarily large and then `p` with
  \[
  e^{e^n}\le p\le 2e^{e^n}
  \]
  (Bertrand). Then `log log p = n+o(1)`, `log M_2=2log p+O(log n)=2e^n+o(e^n)`, so `log log M_2=n+O(1)=(1+o(1))n`; hence
  \[
  M_1=\frac{M_2}{n}=(1+o(1))\frac{M_2}{\log\log M_2}.
  \]

### 6.4 Why the two-scale note does not iterate by itself

- The lift `P(I)` uses a **single outer modulus `p`** common to both physical scales; the second scale is encoded in the index packet `I_2`. Iterating this lifting multiplies representation bounds: Lemma 3 gives factor `72` on each index representation, and Lemma 2 already produces `144k`/`20736k`; a `K`-level nested packet has constants growing at least exponentially in `K` (Tao #5274: "all the constants here are going to grow exponentially in `k` ... not sustainable indefinitely").
- To cover all scales with lower density `1-ε`, one needs infinitely many transitions to new primes. Tao's comment identifies the core difficulty: a graceful prime transition without a large collision spike; the two-scale construction has one common prime throughout. The comment explicitly says transitions may only need to occur rarely (e.g., between hyperdyadic scales `2^{2^j}` and `2^{2^{j+1}}`), and suggests allowing different small-scale block structures across transitions; this remains a conjecture/blueprint, not a proof.
- The proposed `K`-scale toy problem in Tao's second edit requires bounds uniform in `K` for all mixed `r_{P_k,P_{k'}}` with `K` scales `M_k=M_1(\log\log M_1)^k`; the existing two-scale method does not provide uniformity in `K`.

---

## 7. Classical and recent literature check (1950–Dec 2026)

### 7.1 Classical foundational results

| Reference | Verified statement / content | Relation to #749 |
|---|---|---|
| P. Erdős, *Some problems in number theory, combinatorics and combinatorial geometry*, Math. Pannon. 5 (1994), no. 2, 261–269; Problem 1.3, pp. 262–263 (`[Er94b]`; website cites `[Er94b,p.263]`) | Per the erdosproblems.ai library card (image scan read clause-by-clause): for a sequence `A`, `f(n)` = number of representations `n=a_i+a_j`, `g_A(x)=#{n<x:f(n)>0}`. Asks whether each `ε>0` admits `A` with `f(n)<c(ε)` for all `n` and `g_A(x)>(1-ε)x` for all `x`. Records weaker version with upper density >`1-ε`, and says he and Sárközy believed `f(n)<c` forces upper density below `1-ε(c)`. | Original source of #749; confirms both lower-density and upper-density question. The stronger `for all x` vs Lean `liminf` nuance is noted in §2.5. |
| P. Erdős and P. Turán, *On a problem of Sidon in additive number theory, and on some related problems*, J. London Math. Soc. 16 (1941), 212–215 (`[ErTu41]`) | Erdős–Turán conjecture (#28): if `A+A` contains all but finitely many integers, then `limsup 1_A*1_A(n)=∞`. | #749 is a quantitative weakening: lower density `1-ε` instead of cofinite. A negative answer would prove #28 (§8.5). |
| P. Erdős, *On a problem of Sidon in additive number theory*, Acta Sci. Math. (Szeged) 15 (1954), 255–259; *Problems and results in additive number theory*, Colloque sur la théorie des nombres, Bruxelles 1955 (1956), 127–137 | Erdős constructed a basis with `r_A(n)=O(log n)` (1954) and a random basis with `r_A(n) ≍ log n` (1956); asked whether `o(log n)` is possible for sums of two terms. | Shows random bases have unbounded logarithmic reps; not bounded. The 1956 question was answered (unbounded sublogarithmic upper bound) only by the AI-generated Hexagon 2026 preprint below, not by #749. |
| P. Erdős and P. Tetali, *Representations of integers as the sum of k terms*, Random Structures & Algorithms 1 (1990), no. 3, 245–261; DOI `10.1002/rsa.3240010302` | Theorem 1: for each fixed `k`, there is an asymptotic basis of order `k` with the number of representations as a sum of `k` distinct elements of order `Θ(log n)`; random model upper `(6b₂ck+o(1))log n`, lower `C₁ log n`. | Confirms logarithmic rep growth for random k-bases, hence unbounded; does not address bounded reps or lower density. |
| I. Z. Ruzsa, *A just basis*, Monatsh. Math. 109 (1990), no. 2, 145–151; DOI `10.1007/BF01302934` | Theorem 1: for odd prime `p` with `(2/p)=-1`, there is `A⊂[0,3p²]`, `|A|≤12p`, with `A+A⊃[2p²,4p²]`, `σ(n)≤288` all `n`, and `δ(n)≤288` except at most 11 exceptions. Theorem 2: there is a basis `A` of order 2 with `Σ_{n≤N}σ(n)²=O(N)` (`L²`-bounded). Remark 1.2: if the covered interval were an initial segment `[0,cN]`, these blocks could be combined into a basis with bounded `σ`. | Direct ancestor of Bhalla's block. Provides finite bounded-rep blocks with `L∞` self-bound 288 and a basis with `L²` bound, but not an `L∞` basis (that would refute #28). Also shows why a block covering a middle interval cannot simply tile from `0` without a prefix-covering construction. |
| I. Ruzsa Jr., *On a problem of P. Erdős*, Canad. Math. Bull. 15 (1972), no. 2, 309–310 | Constructs a sequence `A` of numbers `5^u v` and `5^u v+1` with `5^u>c₂ log v`, `A(x)<c₁ x/log x`, every large integer is `2^k+a`, and each integer has fewer than an absolute constant of such representations. | Adjacent: bounded reps for a **mixed** sum `2^k + a`, not for `A+A`; does not solve #749. |
| M. B. Nathanson, *Unique representation bases for the integers* (and related papers) | On `ℤ` (not `ℕ`), there exist unique representation bases with bounded reps and arbitrarily sparse counting functions; this is why the phenomenon does not contradict #28 (which is one-sided / `ℕ`). | Caution: bounds on `1_A*1_{-A}` or on `ℤ` do not transfer to `1_A*1_A` on `ℕ`; Tao's #5263 emphasizes the qualitative difference. |

### 7.2 Bounded-representation / density obstructions and upper-density tradeoffs

| Reference | Verified result | Relation |
|---|---|---|
| S. Z. Kiss and Cs. Sándor, *Dense sumsets of Sidon sequences*, arXiv:2103.10349 (18 Mar 2021); published Discrete Math. 2023 (sciencedirect S0195669822000968) | Theorem 4: there exists a Sidon set `A` with `d̲(A+A+A)>0.064`. Their introduction records Erdős's theorem for Sidon sets: `liminf A(n)(log n)^{1/2}/n^{1/2}<∞` (as quoted in Li–Zhang 2026), which implies `d̲(A+A)=0` for Sidon sets (Halberstam–Roth p.89). They note for Sidon sets `1/8 ≤ sup d̄(A+A) ≤ 1/2`. | Rules out ordered `r_A(n)≤2` (Sidon) strongly: lower density of `A+A` is `0`, not `1-ε`. Also shows the three-fold sumset behaves very differently; #749 is specifically two-fold. |
| I. Konstantoulas, *Lower bounds for a conjecture of Erdős and Turán*, Acta Arith. 159(4) (2013), 301–313; DOI `10.4064/aa159-4-1` | Theorem 1 (p.302): if `D = d̄(ℕ\(A+A)) < 1/10`, then `r_A(n)>5` for infinitely many `n`. Contrapositive: if `r_A(n)≤5` eventually, then `d̄(A+A)≤9/10`. Uses `g(z)=Σ_{a∈A}z^a`, parity `S₁+S₃+S₅=g(z²)-P`, Abelian density estimate, Cauchy–Schwarz/Parseval. | Fixed-`C` upper-density tradeoff. It does **not** rule out #749 for varying `C(ε)`, and does not give a lower-density bound. |
| H. Li and Z. Zhang, *An Improvement of Konstantoulas' Density Constant*, arXiv:2605.30922v1 (29 May 2026) | Theorem 1: if `D(E)<7/32` (`E=ℕ\(A+A)`), then `limsup r(n)>5`; contrapositive: `r(n)≤5` eventually `⇒ d̄(A+A)≤25/32`. Theorem 2: if `D(E)<1/2`, then `limsup r(n)>3`; contrapositive `r≤3` eventually `⇒ d̄(A+A)≤1/2`. Theorem 3: if `δ₄>1/16+3D(E)` then `limsup r(n)>7`, where `δ₄=liminf_{t→1⁻}(1-t)S₄(t)`. Proof observes odd representation levels have zero Abel density when eventually bounded, optimizing over even levels. | Newest verified quantitative upper-density obstruction (2026). Directly relevant baseline: any bounded-rep construction with `C≤5` cannot have upper density above `25/32`, and with `C≤3` cannot exceed `1/2`; #749 lower density could still approach `1` only with `C` growing with `1/ε`. Also clarifies `B₂[g]`/Sidon fixed-`g` obstruction. |
| J. Pliego, *On the Erdős–Turán conjecture and the growth of `B₂[g]` sequences*, arXiv:2405.04154v1 (7 May 2024) | Conjecture 1.1 is #28. Conjecture/statement (1.4), attributed to Erdős–Fuchs: for every `g≥2`, every `B₂[g]` sequence has `liminf |A∩[1,x]|/√x =0`; for `g=1` this is proved by Erdős with an extra `(log x)^{1/2}` factor. Theorem 1.1: for each `g≥2` there is a `B₂[g]` sequence with `|A∩[1,x]| ≫ x^{g/(2g+1)}` and every large `n=a₁+a₂+a₃` with `a₃ ≪ n^{1/g}(log n)^{2+1/g}`. | If (1.4) is true, every bounded-representation set is a `B₂[g]` with `d̲(A+A)=0`, so #749 would be **strongly false** (`ε₀=1`). Pliego proves nothing on (1.4); Theorem 1.1 gives only `o(x)` density, not sumset lower density. |
| P. Erdős, A. Sárközy, V. T. Sós and later Chen–Tang literature | On Sidon sets, subset sums, representation functions. Chen (2008) proved `R_m≤288` for all `m` in the modular analogue; Tang–Chen obtained `R_m≤768` for large `m`; Liang–Zhang–Zuo improved asymptotic average to `limsup ℓ_m≤144`. Chen–Tang `On Sárközy–Sós Theorem` and Kuang–Wang 2026 concern prescribed/jumping representation functions on density-one sets, not uniform `L∞` bounds on `A+A`. | Finite modular analogues allow bounded reps because wrap-around identifies high reps; periodicity in `ℕ` forces `r_A(n)=Θ(n)` (§8.2), so modular bounds do not lift automatically. |

### 7.3 Late 2025–2026 preprints and adjacent results

- **A. Astronage (AI-generated, disclosed), *A thin asymptotic basis with sublogarithmic representation function*, Hexagon preprint `hexagon:2612.00888v1` (4 Dec 2026), 12 pp., PDF downloaded 2026-12-18; Lean claim PALOMAR-2026-12-03-000117.**
  - Abstract/Theorem L/Corollary T: there exist `S⊂ℕ` and `C>0` with for all `n≥n₀`,
    \[
    1\le r_S(n)\le C\,\frac{\log n}{\log\log n},
    \]
    and `S(x)=#(S∩[1,x])=O(√x)`. In particular `S+S` is cofinite (lower and upper density 1) and `r_S` is unbounded (sub-logarithmic). Corollary M gives a minimal asymptotic basis with same bounds.
  - Method: 16 successive planes in `V_{16}=(F_p²)^{16}`; at each plane a table of vertical shifts from 3 slopes; Lemma 2.2 gives `1≤r_{T(F),T(H)}(v)≤18^{16}` and line-intersection `≤6`; averaging over linear maps `G∈GL(V)` (Lemma 3.1–3.2) gives bounded fibers; the last three planes use random shifts per depth-13 prefix; union bound over `p^{32}` targets yields the `log p/log log p` mixed-representation factor; stages chosen with `2p_k≤p_{k+1}≤8p_k` and modulus `M_k=p_k^{32}` so coverage intervals `[3M_k,(2L+3)M_k]` overlap and cover every large integer; at most `R=2(L+2)` active stages.
  - Provenance: explicitly "Primarily AI-generated; human understanding: no parts"; "OpenAI Codex (GPT-6.2 series) and Anthropic Claude produced the constructions, proofs and text"; no human checked the mathematics. The paper itself is **not** a proof of #749 (bounds are unbounded); it is the closest known construction and directly exposes the `log p/log log p` bottleneck.
  - Its reference list includes Y. Yang, Zenodo preprint `doi:10.5281/zenodo.22667324` (8 Sep 2026), "Fourth moments, weighted Fourier control, and dense representation levels in complete additive bases" (not independently fetched; Zenodo API 403).
- **W. Howe, G. Huffman, J. Kohlmeyer, L. Kruer, *Balanced additive complements with bounded representation functions*, Hexagon `2611.00758v1` (Nov 2026; AI-generated, no human check).** Constructs `A,B⊂ℕ` with `|a_i−b_i|≤5√b_i`, `A+B` containing all integers `≥16384`, and `r_{A,B}(n)≤47005`; answers a conjecture of Erdős–Sárközy (#1145). Not self-sums and not #749; illustrates bounded mixed reps with two different sets/shared scales.
- **P. Kuang and Y. Wang, *Solutions to Two Problems of Sárközy and Sós on Additive Representation Functions*, arXiv:2607.16613 (2026).** Proves density-one estimates `|r₁(A,n)-f(n)|=o(f(n)^{1/2})` for `f→∞` with `f(n)=o(n/(log n)²)` on a density-one sequence; gives `1≤r_A(n)≪log log n` on a density-one set (as cited by Hexagon), not uniform bounded reps on all `n`, and not lower-density sumset.
- **C. Táfula, *Bounded asymptotic bases for linear forms*, arXiv:2609.11848 (10 Sep 2026).** Proves bounded-rep asymptotic bases exist for every binary vector `(b₁,…,b_h)` except `(1,1)` (for binary `(1,1)` it is #28). Highlights that the two-sum form is the exceptional open case.
- **W. Niu, *An asymptotic Sidon basis of order `3−η`*, arXiv:2607.11351 (13 Jul 2026).** Sidon sets with order-3 representation `3−η`; adjacent to three-fold sumsets, not #749.
- **X.-H. Yan, *The optimal exponent in the Erdős–Fuchs theorem for k-fold sums*, arXiv:2611.30890 (23 Nov 2026)** and **Yan–Guo, *The inverse Erdős–Fuchs problem for k-fold sums*, arXiv:2611.28733 (21 Nov 2026).** Mean-square/Abel-type inverse results; not bounded `L∞` two-sum.
- **T. F. Bloom's wiki card and Plasma AI assessment (erdosproblems.ai/wiki/problems/additive_combinatorics/E0749, updated 15 Oct 2026).** Open. Notes:
  1. Ruzsa's second-moment bound `∑_{n≤x} r_A(n)² ≤ Cx` implies at most `Cx/M²` targets have `r_A(n)>M`; discarding these targets does not construct a bounded-representation generator set; deleting generators can destroy unique reps and needs a separate estimate.
  2. A periodic lift fails: if a nonempty residue class `r mod q` is included in `A`, then for large `n≡2r (mod q)`, pairs of elements in that class summing to `n` grow linearly in `n`.
  These are author-recorded by Plasma AI, not peer-reviewed proofs, but the periodic argument is elementary and verified in §8.2.

### 7.4 Explicit negative search log

Queries executed 2026-12-18 (all returned no #749 solution):
- `export.arxiv.org/api/query` `abs:"Erdos problem 749"` → 0; `abs:"lower density of" AND abs:"A+A"` → 6 unrelated (Kiss–Sándor, Romanoff-type, etc.); `all:"bounded representation" AND all:"additive basis"` → 0; `all:"sumset" AND all:"bounded representation"` → 0; `all:"Erdos-Turan" AND all:"density"` → 1 (Li–Zhang 2605.30922); `all:"asymptotic basis" AND all:"bounded"` → 3 unrelated.
- Web searches for `"Erdos problem 749"`, `"Problem 749" sumset "lower density" 2026`, `bounded representation sumset lower density`, `Erdos-Sarkozy thin bases dense sumset` → aggregators and forum; aiXiv page `erdos-749` claims "not resolved", links mislabeled `aiXiv:2609.02597` (actual arXiv paper is on preprojective algebras).
- Zenodo API direct fetch → `403 Forbidden` (unusual traffic); no solution visible via web snippets; one Zenodo reference via Hexagon (Yang 2026) is adjacent.
- Local `data/problems.yaml` (synced 2026-12-17) records #749 open with 12 forum posts.

---

## 8. Full-close attack blueprint for #749

This section is a mathematical audit and proposed attack plan, not a proof. All new derivations/observations below are explicitly marked as such; they are not attributed to the literature.

### 8.1 Counting lemma: the fundamental geometric constraint

Let `A⊆ℕ` and `C<∞` satisfy `r_A(n)=1_A*1_A(n)≤C` for all `n`, and suppose `d̲(A+A)≥1-ε`. Then for all sufficiently large `N`:
\[
(1-\varepsilon)N \le |(A+A)\cap[1,N]| \le \sum_{n\le N} r_A(n)
   \le |A\cap[1,N]|^2
   \le \sum_{n\le 2N} r_A(n)
   \le 2CN.
\]
Therefore
\[
\sqrt{(1-\varepsilon)N} \le |A\cap[1,N]| \le \sqrt{2CN}
\qquad\text{for all large }N. \tag{8.1}
\]
Consequences:
1. `A` has natural density zero, upper density `O(1/√N)`, and every prefix has `Θ(√N)` elements. In particular, any construction with positive density (periodic, interval, or finite union of residue classes) is impossible.
2. Equivalently, with unordered representation function `u_A(n)=#{{a,a'}: a+a'=n, a≤a'}`, `r_A(n)≤C` means `u_A(n)≤⌊(C+1)/2⌋`; so `A` is a `B₂[g]` set with `g=⌊(C+1)/2⌋`. Conversely a `B₂[g]` set has ordered `r_A(n)≤2g`. Thus #749 is equivalent to: for every `ε>0` there is `g=g(ε)` and a `B₂[g]` sequence `A` with `d̲(A+A)≥1-ε`.
3. `A` cannot have all its mass below `N/2`; the inequality `|A∩[1,N]|≥√((1-ε)N)` forces the counting function to grow like `√N`, and the sumset lower bound forces `∑_{n≤N}r_A(n)≥(1-ε)N`. For `C` near the minimum `1` (or `2` ordered), the representation budget is nearly tight; a positive construction with `ε→0` needs `C=C(ε)→∞`. Known lower bound: Li–Zhang (2026) prove for `C≤5` that `d̄(A+A)≤25/32`, and for `C≤3` that `d̄(A+A)≤1/2`; Kiss–Sándor/Erdős give `d̲(A+A)=0` for `C≤2` (Sidon).
4. Lower density requires the sumset to occupy `(1-ε)` of **every** prefix `[1,N]`, not just a subsequence of endpoints. This is the essential difference from Bhalla's upper-density theorem.

### 8.2 Periodic / modular / tiling lifts: exact failure

- If `A` is periodic modulo `q`, with nonempty residue set `S⊂Z/qZ`, then for any residue `s∈S+S mod q` and `n→∞` with `n≡s (mod q)`, the number of ordered pairs `(a,a')∈A²` with `a+a'=n` is `~ |S|² n/q²` (for each ordered pair `(r₁,r₂)∈S²` with `r₁+r₂≡s`, there are `n/q` choices of `a∈[1,n]` in class `r₁` and then `a'=n-a` is in class `r₂`). So `r_A(n)` grows linearly; also `|A∩[1,N]|≈|S|N/q` contradicts (8.1).
- More generally, any set with positive upper density `δ>0` has `|A∩[1,N]|≳δN` along a subsequence and hence `∑_{n≤2N}r_A(n)=|A∩[1,N]|²`? Precisely `|A∩[1,N]|²≤∑_{n≤2N}r_A(n)≤2CN` gives `|A∩[1,N]|≤√(2CN)`, contradiction for `N` large if `δ>0`. Thus bounded `r_A` forces zero upper density and exact `O(√N)` counting.
- Finite **modular bases** (`A` is an additive basis mod `m` with `r_A` bounded modulo `m`, as in Ruzsa/Chen/Bhalla) do not lift to infinite periodic sets. Lifting a finite modular block requires either (i) placing isolated blocks far apart (upper density only), or (ii) a non-periodic multi-scale overlap controlling cross-collisions (the open problem). The plasma wiki note's periodic argument is exact but only rules out one naive lift.

### 8.3 Multi-scale geometric blocks and exact cross-scale collision budget

The natural positive architecture is a decomposition
\[
A=\bigsqcup_{k\ge0} A_k,\qquad A_k\subset [M_k,M_{k+1}),\qquad M_{k+1}=\lfloor\lambda M_k\rfloor\ (\lambda>1\ \text{fixed}),
\]
or a super-exponential variant `M_{k+1}≍M_k²` with `x_k=M_{k-1}+1` (see §8.6).

For disjoint blocks, ordered representations decompose exactly as
\[
r_A(n)=\sum_{k\ge0} r_{A_k,A_k}(n)
   +2\sum_{i<j} r_{A_i,A_j}(n), \tag{8.2}
\]
where `r_{A_i,A_j}(n)=#{(a,b)∈A_i×A_j:a+b=n}` (zero when `n` is outside the sum interval `[M_i+M_j, M_{i+1}+M_{j+1}]`).

To have `d̲(A+A)≥1-ε` with bounded `r_A`, a sufficient block programme is:

- **(P1) Self-control.** `sup_n r_{A_k,A_k}(n)≤C_self`, with `|A_k|≈c_k√(M_{k+1}−M_k)` and `c_k` bounded below/above.
- **(P2) Prefix coverage.** The self-sum intervals `[2M_k,2M_{k+1}]` (or translated intervals `[2x_k,2x_k+2L_k]`) cover all large `N` with density `≥1-ε` at every prefix; in particular, inside each block, every prefix must have coverage `1-ε`, not just the block average.
- **(P3) Cross-control.** For every `i<k`, `r_{A_i,A_k}(n)≤C_{i,k}` uniformly in `n`, with
  \[
  \sum_{i<k} C_{i,k} \le C_{\mathrm{cross}}
  \qquad\text{uniformly in }k. \tag{8.3}
  \]
Then `r_A(n)≤C_self+2C_cross+ (at most two adjacent self-blocks if sum intervals touch)` uniformly, and `d̲(A+A)≥1-ε`. If the sum intervals of different blocks are disjoint except at endpoints, each `n` sees only one self-block and at most `O(1)` cross-blocks because `M_k` grows geometrically; the constant is uniform.

**Average cross-collision estimate for random-like blocks.** Suppose `A_i` is a random subset of an interval of length `M_i` of size `≈c_i√M_i` (or a `B₂[g]`-like pseudorandom block). For `i<k` with `M_{k}≈λ M_i` and `n` in the overlap range of `A_i+A_k`, the convolution average is
\[
\mathbb E\, r_{A_i,A_k}(n) \;\approx\; \frac{|A_i||A_k|}{\max(M_i,M_k)}
   \approx c_i c_k \sqrt{\frac{M_i}{M_k}}
   = c_i c_k\,\lambda^{-(k-i)/2}. \tag{8.4}
\]
Summing over `d=k-i≥1` gives `∑_d λ^{-d/2} = 1/(√λ−1) = O_λ(1)`. So **on average** cross-collisions are summable and compatible with (8.3); this is the optimistic heuristic behind Tao's remark that with a power gap `M₁≤M₂^{0.99}` mixed counts are "almost certainly bounded." The obstacle is **uniformity in `n` and in `k`**. For independent random blocks, each `n` has an approximately Poisson(`O(1)`) count; across `N` targets the maximum is
\[
\max_{n\le N} r_{A_i,A_k}(n) \;\sim\; \frac{\log N}{\log\log N},
\]
not `O(1)`. This exactly matches the `O(log n/loglog n)` bound in Hexagon `2612.00888`. A probabilistic/LLL/averaging argument with a `poly(N)` union bound cannot produce `L∞=O(1)`; LLL also fails because the bad event "load > C" has constant (not small) probability when the mean is `Ω(1)`.

**Sparsity condition in Bhalla's construction.** In the upper-density proof, cross-control uses (Claim 3.3) "every interval of length `<2p_j` meets `P_j` in `≤36` points." Since `F_{j-1}⊂[1,M_{j-1}]`, one needs `M_{j-1}<2p_j` to force `|P_j∩(n-F_{j-1})|≤36`. Choosing `p_j>M_{j-1}/2` gives `m_j=2p_j²>M_{j-1}²/2`, i.e. the **quadratic scale gap** `M_j≳M_{j-1}²`. This is precisely why the upper-density construction has only a very sparse sequence of good scales, and why inserting geometric intermediate scales breaks the 36-point sparsity: a block of scale `M_j=λM_{j-1}` has `p_j≈√M_j≈√M_{j-1}≪M_{j-1}`, so an interval of length `M_{j-1}` contains `~M_{j-1}/p_j≈√M_{j-1}` points of `P_j`, not `O(1)`.

**Exact lower-density failure of the original spacing.** With `x_j=2M_{j-1}+1`, at `N_j=2x_j-1=4M_{j-1}+1`, `P_j+P_j` starts at `2x_j=N_j+1`, so all sums in `[1,N_j]` lie in `[0,2M_{j-1}]`. Hence `|(A+A)∩[1,N_j]|≤2M_{j-1}=(N_j-1)/2`, giving `d̲(A+A)≤1/2` regardless of `k` and `ε`.

### 8.4 Concrete routes evaluated

#### (a) Periodic / modular / tiling lifts

Rejected by §8.2. Finite modular bases (`Z_{2p²}`) have `r` bounded only because of wrap-around and a fixed finite modulus; repeating residues periodically gives linear growth at large `n`. A direct product of digit-by-digit modular bases also fails for a subtler reason:

**Digit-product obstruction (new observation, elementary counting).** Suppose one attempts a base-`b` product set with allowed digit set `S` at every position, size `s`. Then `|A∩[1,b^k]|=s^k`. Bounded reps requires `s^k=O(b^{k/2})`, i.e. `s≤√b` (up to constants per level; a constant factor `c>1` per digit gives exponential violation `c^k`). But to cover a positive fraction `1-ε` of `b^k` targets using digitwise sums, one needs `S+S` to cover a `(1-ε/k)` fraction of residues, whose unordered pair count is `≤s(s+1)/2`; this forces `s²≥2b(1-o(1))`, contradicting `s≤√b` for large `k` unless `s≈√(2b)`—and then `|A|=((2b)^{1/2})^k=2^{k/2}√(b^k)`, violating `|A|=O(√N)` by `2^{k/2}`. Moreover, even if `S+S` is unique per digit, independent choices of swapping summands at each position generate `2^k` ordered representations of the same `n` for digits where `S+S` is non-degenerate. Thus a naive independent digit product cannot solve #749; a successful digit/automaton construction must impose cross-digit correlations (a finite-state code with unambiguity and Perron eigenvalue `√b`), or keep only a bounded number of active scales (as in §8.6). This observation is consistent with the literature: product sets give `2^k` ordered reps, and `B₂[g]` growth conditions are strictly subtler.

#### (b) Multi-scale geometric blocks (self-sums + overlapping sum intervals)

Take blocks `A_k` at scales `M_{k+1}=λM_k` (or `M_{k+1}=M_k^α`), each independently a finite-field parabola construction (`A(p_k)` with `p_k≈√M_k`, possibly `k`-packets) so that `A_k+A_k` covers `(1-η)` of its self-sum interval `[2x_k,2x_k+2L_k]` and `r_{A_k,A_k}≤C_self` constant (independent of `p_k`). Use overlapping/adjacent intervals `2x_{k+1}≈2x_k+2L_k`.

The **exact collision budget** is (8.2). For uniform control (P3), the only known deterministic method is short-interval sparsity (`≤C` points in an interval of length the previous scale). For geometric scales `M_{k+1}=λM_k`, interval length `M_k` contains `Θ(√M_k)` points, so this fails. Randomly choosing shifts/dilations gives average (8.4) but worst-case `log N/loglog N` (Poisson tail), not `O(1)`. Deterministic `B₂[g]` blocks have bounded self sums and differences, but cross-convolutions between **different** blocks are not bounded by the triangle inequality (one needs a joint `B₂[g]` design across all scales, i.e. a family whose pairwise convolutions are flat). This is precisely Tao's "Goal 3" obstruction in #5261.

#### (c) Probabilistic / Lovász Local Lemma / alteration

- Plain random blocks of size `c√M` in `[M,λM]` have self-sum counts `~Poisson(c²)` and mixed counts `~Poisson(c_i c_k λ^{-(k-i)/2})`. To cover all but `ε` fraction of targets, one needs mean `λ₀≥log(1/ε)`, so the max over `M` targets is at least `~log M/loglog M` with high probability; this is the Hexagon bound and cannot give `L∞=O(1)`.
- LLL does not help: the bad event "mixed load `>C`" has probability `e^{-Θ(C)}` (constant in `M` for fixed `C`), while each target depends on many block elements; the dependency graph degree is polynomial in `M`, and the LLL condition `e·p·D<1` fails for fixed `C`.
- Alteration/deletion: Let `T` be a finite stage with self-sum coverage `T+T=V` and `r_{T,T}≤R` (e.g. Bhalla/Hexagon block), and let `D` be the old set. `D+T` has expected (and for random shifts, max) mixed counts. To reduce all targets with mixed count `>C`, one may delete elements of `T` (or `D`). In a random model with `|D|,|T|≈p^{16}` and `|V|=p^{32}`, each target has `~O(1)` mixed pairs, and the number of bad targets with load `>C` is `~p^{32}/C!`. Each point of `T` participates in `~|D|` mixed pairs, distributed over `~|D|` targets; hitting all bad targets requires covering a `(C+1)`-uniform random hypergraph with `M_bad≈p^{32}/C!` edges on `N≈p^{16}` vertices. A random subset of fraction `δ` misses fraction `~(1-δ)^{C+1}` of bad edges; to miss none requires `δ≈1−M_bad^{-1/(C+1)}`, i.e. `1-δ≈p^{-32/(C+1)}`, which is **almost all** of `T`. Greedy set-cover has the same scale because each vertex covers only `~p^{16}/C!` bad edges and `M_bad/(p^{16}/C!)≈p^{16}=N`. Thus simple deletion/alteration cannot fix the `log p/loglog p` outliers; a structural algebraic table is required (or a genuine hole-based redesign, see §8.5/§8.6). This matches the plasma wiki note: "Discarding these target integers does not construct a set of generators with bounded representation function."
- Sub-random / deterministic low-discrepancy: one could replace the independent shifts at the last planes of the Hexagon table by a low-discrepancy hash so that all `p^{32}` target loads are bounded. The natural concrete candidate is a linear/quadratic shift table `a_q=P(q)` (P a low-degree polynomial or orthogonal-array map from `V₁₃` to `K³`), for which the acceptance condition becomes a system of algebraic equations in the old point `d`; one needs an incidence bound (e.g. Bezout/Weil or a finite-field polynomial method) showing that for every target `v` at most `C` solutions survive. This is a crisp, falsifiable lemma; see §8.6 for the proposed test and fallback.

#### (d) Explicit algebraic parabola-in-dyadic-block design

The finite-field block is the right algebraic gadget for self-sums: Ruzsa's `Q_k={(u,ku²)}` and Bhalla's `B=Q_{m+1}∪Q_{m(m+1)}∪Q_{2m}` give exact bounds `1≤σ_B≤18` and `r_A≤72`. Key strengths:
- Self-sums of a block at scale `M=p²` have `L∞` bound independent of `p` (72 for base, 144k for `k`-packet).
- Short-interval sparsity `≤18` (or `≤36`) on intervals of length `<2p` is algebraic and exact.
- Cross-sums between a **single** new block and an old set of diameter `≤M_old` are bounded by `36` when `M_old<2p`.

Key limitation: this only controls cross sums when the previous scale is `<2p`, forcing `M_old≲√M_new` (quadratic scale gap). For geometric scales, one needs a genuinely new **joint** algebraic family (all scales share one modulus or one linear code) or a prefix-covering local block. The two-scale note demonstrates a joint construction for **two** scales using a shared outer modulus and an index packet: `r_{P_1,P_2}≤144k`, `r_{P_2}≤20736k`, and coverage `≤ε` on `[0,M_i)`. Its limitation is multiplicative constant growth under iteration (`72` per lift) and the need for infinitely many prime transitions. The `L²` method of Ruzsa (1990) glues lacunary blocks with random shifts and achieves `∑ r^2=O(N)` but not `L∞`; if a joint algebraic family for `K` scales could keep `r_{P_k,P_{k'}}` bounded uniformly in `K` and the transition costs bounded, it would solve the lower-density problem (and if coverage were made complete, would refute #28; therefore a genuine #749 solution must leave `ε` holes).

### 8.5 Negative route (disproof of #749) — exact logical relations

Let `¬749` denote the negation of the formal statement:
\[
\exists\varepsilon_0>0\ \ \forall A\subseteq\mathbb N\ \ \forall C<\infty:
\quad
\bigl(\forall n,\ r_A(n)\le C\bigr)\ \Longrightarrow\ \underline d(A+A) < 1-\varepsilon_0. \tag{8.5}
\]
(The formal negation of `1-ε ≤ lowerDensity` is `<`; the infimum/liminf version is equivalent to the displayed implication with `1-ε₀` replaced by `≤1-ε₀` up to replacing `ε₀` by `ε₀/2`.)

**Claim 8.5.1 (¬749 ⇒ #28).** Suppose (8.5). Let `A⊆ℕ` be an asymptotic basis of order 2, i.e. `ℕ\(A+A)` is finite. Then `d̲(A+A)=1≥1-ε₀`. By contrapositive of (8.5), `r_A` is not bounded; hence `limsup r_A(n)=∞`. This is exactly Erdős–Turán #28 (ordered or unordered versions are equivalent up to factor 2 and diagonal terms). ∎

Remarks:
- Quantifiers matter: `¬749` gives a **single** `ε₀>0` that works for every bounded-representation set, with no dependence on `C`. It is therefore stronger than the per-`C` upper-density belief of Erdős–Sárközy (`ε_C>0` for each `C`), and far stronger than #28 (which only forbids a *cofinite* sumset). A disproof of #749 would settle #28 positively and would give a uniform density gap; conversely #28 true does not by itself give `¬749` (since #28 only excludes the `ε=0` endpoint).
- `¬#28` (existence of an asymptotic basis with bounded `r_A`) implies `#749` trivially with `C=C(A)` and all `ε>0` (lower density `1`). Thus `#749` is strictly weaker than the negation of #28; one cannot expect a disproof of #28 from #749, only a proof of #28 from `¬749`.
- **Stronger negative hypothesis (Erdős–Fuchs, recorded by Pliego 2024, (1.4)).** If for every `g≥2` every `B₂[g]` sequence satisfies `liminf_{x→∞}|A∩[1,x]|/√x =0`, then along `x_k` with `|A∩[1,x_k]|=o(√x_k)`,
  \[
  |(A+A)\cap[1,x_k]|\le |A\cap[1,x_k]|^2=o(x_k),
  \]
  hence `d̲(A+A)=0`. For `g=1` (Sidon), the analogous `liminf` bound with an extra `(log x)^{1/2}` is a theorem of Erdős (as quoted by Kiss–Sándor and Li–Zhang), giving `d̲(A+A)=0` for Sidon sets. For `g≥2` the full `liminf` statement is open; it would imply `#28` and would disprove #749 with `ε₀=1`. It is strictly stronger than needed for `¬749`; a proof of the weaker uniform gap (8.5) might conceivably be easier, but no such proof is known.
- Could #749 be false "without solving #28"? No: by Claim 8.5.1, any valid proof of `¬749` is a valid proof of #28. Logically, #749 can be false only in a world where #28 is true; mathematically, a disproof resolves #28 affirmatively. (Of course, one might prove `¬749` using a theorem stated in different language; it would still settle #28.)

### 8.6 Recommended concrete attack plan (#1) for Codex 6.3 Astra

**Working hypothesis to attack: #749 is TRUE (positive answer), with a construction that keeps `ε` holes in every prefix, not a cofinite basis.** The reason is that the only known lower-density problem where a positive construction exists at density 1 is Hexagon `2612.00888`, and its only deficiency is the unbounded `log n/loglog n` bound; meanwhile a full deterministic repair of a cofinite stage would refute #28, so a realistic proof must genuinely exploit the allowed `ε`-fraction holes. We propose a **prefix-covering tiled-block programme** with a finite-field local lemma plus a `x_j=M_{j-1}+1` retiling. This is the most concrete and Lean-friendly path found in this audit.

#### Step 0: exact finite-scale target (new formulation)

Weaken/reframe #749 as a sequence of finite prefix-covering blocks. Define a **prefix-covering block at scale `p`** to be a finite set `B_p⊂[0,m_p)`, `m_p=2p²`, with constants `C=C(ε)` and `η=η(ε)>0` such that:

1. **Self-rep bound:** `r_{B_p}(n)≤C` for all integers `n` (where `B_p` is viewed in `[0,m_p)` with exact integer sums, not modulo `m_p`).
2. **Prefix coverage:** for every `N∈[1,2m_p]`,
   \[
   |(B_p+B_p)\cap[1,N]|\ge (1-\eta)N. \tag{8.6}
   \]
   (This is the property missing from `A(p)`: `A(p)+A(p)` has initial holes `1…p-1` and covers only a constant fraction `<1` of `[0,m_p)` in its first layer; `|B_p+B_p|/2m_p` alone is not enough.)
3. **Short-interval sparsity:** every interval of length `<2p` meets `B_p` in `≤C_sp` points (with `C_sp` independent of `p`; e.g. `18s` if `B_p` is a union of `s=s(ε)` translated copies of `A(p)`).
4. **(Optional) compatibility:** if `B_p` is assembled from `s` copies `A(p;m_i)` for distinct nonresidues/slopes, all pairwise cross sums satisfy `r_{A(p;m_i),A(p;m_j)}≤C_cross` uniformly in `p`.

**Tiling lemma (new, elementary).** Suppose for every sufficiently large prime `p_j` (chosen recursively) we have `B_j=B_{p_j}` satisfying (1)–(3) with constants independent of `j`, where `m_j:=2p_j²` and `B_j⊂[0,m_j)`. Define recursively `M_0:=0`,
\[
x_j:=M_{j-1}+1,\qquad P_j:=x_j+B_j,\qquad M_j:=x_j+m_j-1 = M_{j-1}+m_j,
\]
and `A:=⋃_{j≥1}P_j`. Choose `p_j` such that
\[
p_j>\max\!\left(11,\frac{M_{j-1}}{2}\right), \tag{8.7}
\]
so `m_j>M_{j-1}²/2` and hence `M_j>M_{j-1}+k M_{j-1}²/2` (quadratic growth) and `M_j>2M_{j-1}` for large `j`, while `m_j=2p_j²` still satisfies `M_{j-1}<2p_j` (short-interval sparsity applies). Then:

- **Self-sum intervals tile up to a single-integer seam:** `P_j=x_j+B_j⊂[x_j,M_j]` with `M_j=x_j+m_j-1` and `B_j⊂[0,m_j)`, so `P_j+P_j⊂[2x_j,2x_j+2m_j-2]=[2M_{j-1}+2,2M_j]`; the next interval starts at `2x_{j+1}=2M_j+2`. Thus consecutive closed self-sum intervals leave at most the single integer `2M_j+1` between them (the total number of such seams up to `N` is `O(log log N)=o(N)`, absorbed in the density error, or absorbed by a one-integer shift of the block indexing), and every `n` lies in at most one self-sum interval.
- **Lower density:** For `N∈[2M_{j-1}+2, 2M_j]`, write `N=2M_{j-1}+2+L` with `0≤L≤2m_j-2`. Holes from previous blocks are at most `∑_{i<j}η 2m_i` (by the prefix bounds (8.6)); holes inside the current block are at most `2η N`? More precisely, coverage inside `[2x_j,2x_j+2m_j-2]` is `≥ (1-η)` of every prefix of length `L+1` (with the single seam point `2M_j+1` counted by the same `O(1)`); previous prefix `[1,2x_j-1]` has coverage `≥1-η` (induction). Hence for all `N`,
  \[
  |(A+A)\cap[1,N]| \ge (1-\eta)\,N - O(C_0)
  \]
  (absorbing boundaries), so `d̲(A+A)≥1-η`. Choose `η<ε`.
- **Representation bound:** For any `n` in the self-sum interval of block `j` (unique except endpoints), contributions are:
  - `P_j+P_j`: `≤C` by (1).
  - `P_i+P_j` for `i<j`: group by larger index `j`; `F_{j-1}:=⋃_{i<j}P_i⊂[1,M_{j-1}]`. Then
    \[
    r_{F_{j-1},P_j}(n)=|P_j\cap(n-F_{j-1})|\le C_{\rm sp}
    \]
    because `n-F_{j-1}` is an interval of length `<M_{j-1}<2p_j`, by (3). Same for `P_j+F_{j-1}`; factor 2 gives `≤2C_sp`.
  - Which larger indices `j` can contribute to a fixed `n`? A mixed sum with `P_j` is nonzero only if `min(F_{j-1})+min(P_j)≤n≤M_{j-1}+M_j`, i.e. `M_{j-1}<n≤M_j+M_{j-1}`. Since `M_j>c M_{j-1}²`, the intervals `(M_{j-1},M_j+M_{j-1}]` have bounded overlap (at most 2 for large `j`), so at most two `j` values contribute. (At boundaries, at most one additional self-block; absorb in constant.) Thus
    \[
    r_A(n)\le C + 2\cdot(2C_{\rm sp}) + 2C \quad\text{(safe bound)}
    \]
    uniformly in `n`.
- Consequently `A` has `d̲(A+A)≥1-η>1-ε` and `r_A(n)≤C'` for every `n`, proving #749 positively—**provided** the prefix-covering block `B_p` exists.

**Important consistency check.** The tiling lemma leaves holes of relative fraction `η>0` in every block (because (8.6) only gives `1-η`), so the resulting `A+A` is not cofinite; the construction does **not** refute #28. If one attempted instead to build a `B_p` with coverage `1-o(1)` and a uniform `C`, that would produce a cofinite basis with bounded reps and hence disprove #28; such a strong local lemma should be treated as highly suspect unless one is intentionally disproving #28. The allowed `ε` holes are essential.

#### Step 1: build `B_p` from `s` copies of the parabola block (concrete route)

The base block `A(p)` from Bhalla §5.3 is already a `B₂[O(1)]`-like finite block with `r≤72` and short-interval sparsity `18` on intervals `<2p`. Its deficiencies for (8.6) are:
- initial holes `1,…,p-1` (since `0∈A(p)`, min positive element `p`; in fact `A(p)+A(p)` has `1,…,p-1` uncovered);
- its first layer `[0,m_p)` has coverage `≈0.76–0.85` (empirically for p=13…101), and the total `[0,2m_p)` has holes both at the bottom of the first `m_p`-layer and top of the last layer.

To build `B_p` with `(1-η)` prefix coverage, try in order:

1. **Multi-slope union.** Choose `s=s(η)` distinct admissible nonresidues `m_1,…,m_s` modulo `p` (more precisely `m_i` with `m_i+1,3m_i+1,m_i+3` nonzero) and let `A_i=A(p;m_i)` be the corresponding Bhalla blocks (all supported in `[0,m_p)`). Put `B_p:=⋃_{i=1}^s A_i`. Then:
   - `|B_p|≤6sp=O_s(√m_p)`; the constant `s` is fixed for a fixed `η`.
   - For each `i`, `r_{A_i}(n)≤72`. To bound cross-reps `r_{A_i,A_j}(n)`, examine the finite-field sum equations with two different slope triples; choose `m_i` so that no cross pair of slopes has `λ+μ≡0 (mod p)` (finitely many forbidden ratios depending on `s`; exists for large `p`). Then each ordered branch pair has a nondegenerate quadratic, giving `r_{A_i,A_j}(n)≤O_s(1)` (constant independent of `p`); total `r_{B_p}≤C_s` constant.
   - Short-interval sparsity: each `A_i` meets an interval of length `<2p` in `≤18` points; union gives `≤18s`.
   - **Coverage:** empirically each `A_i+A_i` covers `~76–85%` of the first layer; if the hole patterns for different `m_i` behave pseudorandomly/independently, the union of `s` self-sumsets (and cross-sumsets) should cover fraction `≥1-(0.25)^s` or better on `[0,2m_p)`; choose `s≈log(1/η)/log4`. This is a finite-field character-sum / averaging problem: for distinct slopes, the number of `(x,y)` with `(x,y)∉A_i+A_i` simultaneously can be bounded by expanding in multiplicative characters; or one can use a probabilistic choice of `m_i` and a union bound over `O(p²)` targets only if the per-target miss probability decays faster than `p^{-2}`—this is the same union-bound obstruction as before. A deterministic character-sum estimate (Weil bound / quadratic character orthogonality) should be attempted; if it cannot beat `p^{-2}`, a different device (below) is needed. **Do not assume independence; verify with exact finite-field counts for small primes and derive a proved bound before claiming (8.6).**
2. **Initial-gap filler.** Regardless of `s`, the first `p-1` sums after `2x_j` remain holes because every `A_i` has min positive element `p`. Fill the initial gap by adjoining a small scaled block `C_j` of size `O(√p)` at the start (or just above `x_j`): e.g. take a smaller Bhalla block with prime `q≈√p` (modulus `q²≈p`) and translate it to start at `x_j`; its support length `~q²≈p` and its sumset covers a positive fraction of `[0,p]`; iterate recursively for its own initial gap `q` down to `p^{1/4}`, etc. This is a **finite cascade** of depth `O(log log p)` with element counts `O(√p)+O(p^{1/4})+…=O(√p)` (negligible relative to `√m_p=p`), and each scale sees at most `O(1)` active lower-scale blocks because scales are quadratic in each other; the representation budget adds `O(1)` per active level (verify nesting constants carefully). If a recursive cascade is used, the prefix coverage of the filler must be proved by induction on `p`; this is a finite-version bootstrap of the same tiling lemma at scale `p` (not circular: it stops when `q<13`, a finite base case).
3. **Alternative filler via a small additive basis of `[0,p]`.** If a recursive cascade is too heavy, add a set `S_p⊂[0,p]` of size `O(√p)` with `S_p+S_p` covering a fixed fraction of every prefix `[0,N]`, `N≤p` (e.g. `S_p={0,1,…,⌊√p⌋}∪{0,⌊√p⌋,2⌊√p⌋,…}` gives a base-`√p` rectangle whose sums cover all of `[0,p]` with `O(1)` multiplicity; check multiplicity `≤4` and cross terms with `A_i` using sparsity of `A_i` on intervals length `p`? Note `A_i` has rows length `p`, each row ≤6 points; an interval of length `p` can meet 1–2 rows, so `≤12` points; `S_p` has `O(√p)` elements; cross `A_i+S_p` bound may be `O(√p)` unless `S_p` is chosen to interact sparsely; this requires careful count. The cascade option reuses the same sparse-block structure and is cleaner.)
4. **Explicit small-`p` computational probe (recommended before proof).** For primes `p=13,17,19,23,31,47`, compute `A(p;m)` for all admissible `m`, the hole sets in `[0,m_p)` and `[0,2m_p)`, and test:
   - max prefix hole fraction of `A_i+A_i` alone, and of union over `s=2,3,4` distinct `m_i` (including cross sums);
   - whether the worst prefix is always the initial gap `[1,p)` or near block boundaries;
   - whether union coverage reaches `1-η` for `η≈1/8,1/16`;
   - max `r_{B_p}` and max cross `r_{A_i,A_j}`.
   Use exact finite arrays (sizes `2p²≤2·101²` manageable) and record all constants. This will either produce a table of verified finite blocks or refute the multi-slope independence heuristic immediately.
5. **If multi-slope union fails to give a proved uniform prefix bound:** pivot to the Hexagon/16-plane arithmetic-progression-line route (§8.6 Step 3) with a deterministic low-discrepancy shift table or a holey stage lemma.

#### Step 2: formalize the tiling lemma in Lean (independent of Step 1)

This is a clean, reusable Lean target:
- Define `blockSumCover B m eta := ∀ N∈[1,2m], (1-eta)*N ≤ |(B+B)∩[1,N]|` and `repBound B C := ∀ n, r_B(n)≤C`, `shortSparsity B p Csp := ∀ interval length<2p, |B∩I|≤Csp`.
- Prove: given a sequence `B_j` with uniform `C,Csp,eta<ε`, primes `p_j` with `M_{j-1}<2p_j` and `m_j=2p_j²`, the tiled `A=⋃(x_j+B_j)` with `x_j=M_{j-1}+1` satisfies `r_A(n)≤max(C,2C_cross)+...` and `lowerDensity(A+A)≥1-eta-δ`. Pay special attention to:
  - the endpoint overlap of adjacent self-sum intervals and the “at most two mixed `j`” lemma from `M_{j+1}≥2M_j` / `M_j≳M_{j-1}²`;
  - the exact indexing `x_j=M_{j-1}+1`, `M_j=x_j+m_j-1` and the half-open/closed interval conventions;
  - finite initial `n` (absorb into constant);
  - the use of `Nat`/`Set` `lowerDensity` from `Density.lean` and `sumRep` from `Convolution.lean`.
- This Lean part is independent of the unresolved finite-field lemma, so Codex can start it immediately and verify the assembly.

#### Step 3: fallback concrete route — deterministic/holey 16-plane stage

If Step 1's finite-field coverage lemma is too hard, use the Hexagon `2612.00888` stage architecture (already Lean-verified for its pointwise/thinness statements per its Palomar note) with two changes:

1. **Replace the random last-three-plane shift choice** (Lemma 4.3 of Hexagon) by a deterministic algebraic/orthogonal-array table on depth-13 prefixes (or a holey table that discards a fraction `η` of depth-13 prefixes) to seek a uniform mixed bound `C` independent of `p`, for `(1-η)` of targets; if full coverage is retained, be aware this would disprove #28 if combined with the stage iteration.
2. **Keep a holey coverage interval:** restrict the stage's accepted prefix tree so that `T+T` covers at least `(1-η)` of every prefix of `[M_k,(L+2)M_k)` (rather than all of `V`), so the geometric iteration with `p_{k+1}∈[2p_k,8p_k]` and `R=O(1)` active stages yields `d̲(S+S)≥1-O(Rη)` without a contradiction with #28. Prove the analogous of Hexagon's Lemma 6.2/6.3: coverage with `η` holes and mixed bound `C`; choose `η=ε/(4R)`.

The exact algebraic subproblem to test: in Hexagon Lemma 4.3, after depth 13 one has `N_{13}(v)≤C_{13}p³` old points, each lying in a line fiber, and each needs one of `3³=27` shift vectors from `K³`. Choosing one shift per prefix independently from `p³` options makes the load of each of the `p^{32}` targets a sum of ~`p^{32}` sparse indicators with mean `O(1)`; the maximum is `Θ(log p/loglog p)`. A deterministic table `a_q=P(q)` with `P` a low-degree map (linear/quadratic in the 13 prefix coordinates) turns each target's acceptance condition into a bounded-degree system over `F_p`; prove an incidence bound (Bezout / polynomial method / additive energy) that the number of accepted old points per target is `≤C`, or determine the optimal exponent. Run a small-`p` search over low-degree `P` and orthogonal arrays to see if `C` can be made independent of `p`.

#### Step 4: negative fallback

If the positive fabric fails and one wants to attack `¬749`, the only rigorous route is to prove a uniform density gap (8.5) for all `B₂[g]`, e.g. a quantitative version of the Erdős–Fuchs `liminf |A∩[1,x]|/√x=0` conjecture (or at least a uniform bound on the upper density of `A+A` independent of `C` for some `ε₀>0`). This would immediately settle #28 positively; no existing technique gets a `C`-uniform bound beyond Konstantoulas/Li–Zhang's fixed-`C` constants. It is therefore strategically a much harder target than the positive tiling-with-holes route; do not spend the first attack cycle there.

#### Step 5: exact deliverables / acceptance criteria for Codex 6.3 Astra

- **Lean 4 target:** a new file importing `FormalConjectures.ErdosProblems.«749»` (or self-contained using `Density.lean`/`Convolution.lean`) proving either `Erdos749.erdos_749` (positive) or its negation (negative), with no `sorry`, no added `axiom`, and kernel-checked.
- **Mathematical proof artifacts:**
  - A proved finite-scale **prefix-covering block lemma** with explicit constants `C(η),C_sp(η)` and an explicit construction/algorithm for `B_p` (or a proved impossibility of such blocks for some `η`).
  - The tiling lemma (§8.6 Step 2) with all endpoints/active-index cases verified.
  - An explicit record of all constants vs `ε` and a check that `C` does not depend on `p` or `j`.
- **Consistency guard:** if the constructed set has `A+A` cofinite and `r_A≤C`, stop and double-check—this would contradict #28 (open, generally believed true), so an error is more likely than a #28 counterexample; a valid #749 proof should retain an `ε`-fraction of holes in every prefix (or genuinely solve #28 negatively as a stronger claimed theorem).

---

## 9. Summary of exact facts to retain

1. **Exact Lean signature** (commit `7db2ea3b...`):
   ```lean
   @[category research open, question, AMS 11]
   theorem erdos_749 : ∀ ε > (0 : ℝ),
       ∃ A : Set ℕ, 1 - ε ≤ lowerDensity (A + A) ∧
       ((Nat.cast (R := ℝ) ∘ sumRep A) ≪ (fun n => (1: ℝ))) := by
     sorry
   ```
   with `lowerDensity` = `atTop.liminf` of `partialDensity` (default relative set `univ`), and `sumRep A n = #{(a,b)∈A×A : a+b=n}` (ordered).
2. **April 2026 upper-density proof:** finite-field union of three parabolas `B=Q_{m+1}∪Q_{m(m+1)}∪Q_{2m}` in `F_p²` with `1≤σ_B≤18` and `m` a quadratic nonresidue avoiding `-1,-1/3,-3`; `A=A_1∪(A_1+p)` modulo `2p²`; base block `r_A≤72`, one-step residue coverage, short-interval sparsity `≤18` per `<2p`; `k`-packet `Q(p)` with `r≤144k`, misses `≤m_p`, sparsity `≤36`; recursive blocks at `x_j=2M_{j-1}+1`, primes `p_j>max(11,M_{j-1}/2)`, giving `r_A(n)≤144k+72`, upper density `≥1-1/(2k)` for `1/(2k)<ε`.
3. **Lower-density obstruction:** this construction has gaps before `2x_j`: at `N=2x_j-1`, coverage `≤1/2`; lower density fails regardless of `k`. The blockers for repair are (i) the need for `|A∩[1,N]|=Θ(√N)` at every prefix (no periodic/positive-density lift; independent digit products violate counting or produce `2^k` ordered reps); (ii) geometric-scale cross collisions: deterministic short-interval sparsity requires `M_{j-1}<2p_j`, i.e. quadratic scale gap; random geometric blocks give worst-case `log N/loglog N` (matching Hexagon `2612.00888`), not `O(1)`; LLL/deletion fail quantitatively; (iii) a prefix-covering finite block at every scale is missing from Ruzsa/Bhalla blocks (their sumset covers a middle/block-average interval, not every prefix).
4. **Two-scale note:** exact `M_1≍M_2/loglog M_2`, `C_ε=20736k`, `k=⌊2/ε⌋+1`, via shared outer modulus `p` and inner index packet of prime `q`; iteration multiplies constants (`72` per lift) and prime transitions are unresolved.
5. **Key 2026 citations:** Li–Zhang `arXiv:2605.30922` (`r≤5 ⇒ d̄(A+A)≤25/32`, `r≤3 ⇒ d̄≤1/2`); Pliego `arXiv:2405.04154` (Erdős–Fuchs `B₂[g]` `liminf /√x=0` conjecture ⇒ `d̲(A+A)=0` ⇒ #749 false strongly); Hexagon `2612.00888v1` (AI-generated, cofinite basis, `1≤r_S≤C log n/loglog n`, `S(x)=O(√x)`; does not solve #749); Fredholm/other 2026 works do not touch the lower-density bounded-rep question.
6. **Negative route:** `¬749 ⇒ #28` with a uniform `ε₀` independent of `C`; `¬#28 ⇒ #749`; so a disproof of #749 resolves #28 affirmatively. The Erdős–Fuchs `B₂[g]` conjecture is stronger than needed for `¬749` and would give `d̲(A+A)=0`.
7. **#1 attack plan:** build a finite **prefix-covering block** `B_p⊂[0,2p²)` (multi-slope union of Bhalla blocks plus a recursive/cascade filler for the initial `<p` gap; verify prefix coverage `≥1-η` on every `N` and constant `L∞`/short-sparsity via exact finite-field algebra), then retile with `x_j=M_{j-1}+1` (not `2M_{j-1}+1`) using the proved tiling lemma (self-sum intervals adjacent; at most two active mixed indices because scales grow quadratically; mixed counts bounded by short-interval sparsity). Keep `η>0` holes to avoid contradicting #28. Start Lean on the tiling lemma immediately; run the small-prime computational probe for the prefix-block lemma in parallel.

---

*End of dossier. All external claims are tied to the fetched sources above; statements marked "new observation" or "proposed" are this audit's mathematical analysis, not literature claims.*
