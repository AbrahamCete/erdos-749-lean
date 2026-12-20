import Erdos749.ShieldSupply

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa Erdos749.Moment.Prism
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Shield

/-! A flexible fourth hit. At intensity at most one half, the
top four-hit marginal can be anything from zero to its product value.
Bonferroni inversion keeps all three lower marked moments fixed. -/

open Marked Exposure
variable {a : Coin} {n : ℕ} {S : V} {δ t : ℝ} {v : Draw V}

def trim4 (t : ℝ) (j : ℕ) := if j ≤ 3 then 1 else if j = 4 then t else 0

def atoms (a : Coin) (n : ℕ) (t : ℝ) (S : V) :=
  invert (slots n) (entry (a.prob n) (trim4 t)) S

lemma null_top (a : Coin) (n : ℕ) (t : ℝ) (ht : 4 < S.card ∨ (t=0 ∧ 4 ≤ S.card)) :
    atoms a n t S = 0 := by
  unfold atoms invert
  refine sum_eq_zero fun T hT => ?_
  have hi := card_le_card (mem_filter.mp hT).2
  have he : trim4 t T.card = 0 := by
    unfold trim4
    split_ifs <;> first | rfl | omega | exact (ht.resolve_left (by omega)).1
  simp [entry,he]

lemma valid (h : Profile a δ) (hn : a.total n ≤ 1/2) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hs : S ⊆ slots n) : 0 ≤ atoms a n t S := by
  by_cases hc : S.card ≤ 4
  case neg => rw [null_top _ _ _ (Or.inl (not_le.mp hc))]
  unfold atoms
  rw [invert_coeff _ _ hs (by intro j hj; unfold trim4; split_ifs <;> first | rfl | omega)]
  apply mul_nonneg (prod_nonneg fun _ _ => a.prob_pos _ _)
  let B := slots n \ S
  let e := elem (a.prob n) B
  have h₀ : e 0 = 1 := by simp [e,elem]
  have h₁ : e 1 ≤ 1/2 := by
    refine (h.toFits.erased n hc 1 (by decide)).2.trans ?_
    simpa [limitE] using hn
  have h₃ : e 3 ≤ 1/2 := by
    refine (h.toFits.erased n hc 3 (by decide)).2.trans ?_
    have hb := pow_le_pow_left₀ (total_pos _ _) hn 3
    norm_num [limitE,Nat.factorial] at hb ⊢
    linarith
  have hp (j) : 0 ≤ e j := elem_pos (a.prob_pos n) B j
  have ht₁ := mul_le_of_le_one_left (hp 1) ht.2
  have ht₃ := mul_le_of_le_one_left (hp 3) ht.2
  change 0 ≤ ∑ j ∈ range 6, (-1:ℝ)^j * trim4 t (j+S.card) * e j
  interval_cases S.card <;> norm_num [Finset.sum_range_succ,trim4] <;>
    linarith only [h₀,h₁,h₃,hp 2,ht₁,ht₃,ht.1,mul_nonneg ht.1 (hp 2),
      mul_nonneg ht.1 (hp 4),congrArg (t * ·) h₀]

def Flexible (a : Coin) (n : ℕ) (t : ℝ) (v : Draw V) :=
  v.On (fun H => H ⊆ slots n ∧ H.card ≤ 4 ∧ (t=0 → H.card ≤ 3)) ∧
  ∀ U ⊆ slots n, v.E (Marked.test U) = entry (a.prob n) (trim4 t) U

lemma choose_top (h : Profile a δ) (hn : a.total n ≤ 1/2) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ v, Flexible a n t v := by
  let T := (slots n).powerset
  have hw (X) (hx : X ∈ T) := valid h hn ht (mem_powerset.mp hx)
  have he : ∑ X ∈ T, atoms a n t X = 1 := by
    have hh := marginal (empty_subset (slots n)) (entry (a.prob n) (trim4 t))
    simpa [atoms,Marked.test,entry,trim4,T] using hh
  refine ⟨Draw.weighted T _ hw he,?_,fun _ hh => marginal hh _⟩
  intro f hf
  rw [Draw.weighted_E]
  refine sum_nonneg fun X hx => ?_
  by_cases hc : X.card ≤ 4 ∧ (t=0 → X.card ≤ 3)
  · exact mul_nonneg (hw _ hx) (hf X ⟨mem_powerset.mp hx,hc⟩)
  · push Not at hc
    rw [null_top a n t (by by_cases h : X.card ≤ 4
                           · exact Or.inr ⟨(hc h).1,(hc h).2⟩
                           · exact Or.inl (not_le.mp h)),zero_mul]

end Erdos749.Moment.Shield
