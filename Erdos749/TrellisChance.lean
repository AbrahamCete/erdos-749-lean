import Erdos749.TrellisGraph

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped BigOperators
variable {Ω Γ ι : Type} [Fintype Ω] {P Q : Ω → Prop} {a b : ℝ}

def tick (p : Prop) : ℝ := if p then 1 else 0

@[simp] lemma tick_of {p : Prop} (hp : p) : tick p = 1 := ite_eq_left hp
@[simp] lemma tick_not {p : Prop} (hp : ¬p) : tick p = 0 := ite_eq_right hp
lemma tick_nonneg (p : Prop) : 0 ≤ tick p := by unfold tick; split <;> norm_num

lemma tick_sum (s : Finset ι) (q : ι → Prop) :
    ∑ i ∈ s, tick (q i) = #{i ∈ s | q i} := by simp [tick]

lemma avg_le {f g : Ω → ℝ} (h : ∀ w, f w ≤ g w) :
    (𝔼 w, f w) ≤ 𝔼 w, g w := by
  simp only [expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun w _ => h w)) (by positivity)

lemma avg_sum (s : Finset ι) (f : Ω → ι → ℝ) :
    (𝔼 w, ∑ i ∈ s, f w i) = ∑ i ∈ s, 𝔼 w, f w i := by
  simp only [expect_eq_sum_div_card, div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_comm]

lemma avg_comm [Fintype Γ] (f : Ω → Γ → ℝ) :
    (𝔼 w, 𝔼 z, f w z) = 𝔼 z, 𝔼 w, f w z := by
  simp only [expect_eq_sum_div_card, div_eq_mul_inv, ← Finset.sum_mul]
  rw [sum_comm, mul_right_comm]

lemma avg_pi [Fintype ι] (f : ι → Ω → ℝ) :
    (𝔼 w : ι → Ω, ∏ i, f i (w i)) = ∏ i, 𝔼 z, f i z := by
  rw [expect_eq_sum_div_card, ← Fintype.prod_sum]
  simp only [expect_eq_sum_div_card, Finset.prod_div_distrib, card_univ,
    Fintype.card_fun, Nat.cast_pow, prod_const]

def prob (P : Ω → Prop) : ℝ := 𝔼 w, tick (P w)

lemma prob_count (P : Ω → Prop) :
    prob P = (#{w | P w} : ℝ) / Fintype.card Ω := by
  rw [prob, expect_eq_sum_div_card, tick_sum, card_univ]

lemma prob_markov {f : Ω → ℝ} (hf : ∀ w, 0 ≤ f w) (ha : 0 < a)
    (h : ∀ w, P w → a ≤ f w) : prob P ≤ (𝔼 w, f w) / a := by
  rw [le_div_iff₀ ha, prob, expect_mul]
  apply avg_le
  intro w
  by_cases hw : P w
  · simpa only [tick_of hw, one_mul] using h w hw
  · rw [tick_not hw, zero_mul]
    exact hf _

/-- A lower bound $1-a$ on the chance of a good event. -/
def Safe (P : Ω → Prop) (a : ℝ) : Prop := prob (fun w => ¬P w) ≤ a

lemma Safe.weaken (h : Safe P a) (hab : a ≤ b) : Safe P b := le_trans h hab

lemma Safe.mono (h : Safe P a) (hp : ∀ w, P w → Q w) : Safe Q a := by
  refine le_trans (avg_le ?_) h
  intro w
  by_cases hw : P w
  · simp [hw, hp w hw]
  · unfold tick; split <;> simp

lemma Safe.both (h : Safe P a) (g : Safe Q b) :
    Safe (fun w => P w ∧ Q w) (a+b) := by
  refine le_trans ?_ (add_le_add h g)
  rw [prob, prob, prob, ← Finset.expect_add_distrib]
  apply avg_le
  intro w
  by_cases p : P w <;> by_cases q : Q w <;> norm_num [tick, p, q]

lemma safe_all (s : Finset ι) (p : ι → Ω → Prop) (cost : ι → ℝ)
    (h : ∀ i ∈ s, Safe (p i) (cost i)) :
    Safe (fun w => ∀ i ∈ s, p i w) (∑ i ∈ s, cost i) := by
  refine le_trans ?_ (sum_le_sum h)
  simp only [prob, ← avg_sum]
  apply avg_le
  intro w
  by_cases hw : ∀ i ∈ s, p i w
  · rw [tick_not (not_not.mpr hw)]
    exact sum_nonneg fun _ _ => tick_nonneg _
  · push Not at hw
    obtain ⟨i, hi, hpi⟩ := hw
    refine le_trans ?_ (single_le_sum (f := fun j => tick (¬ p j w))
      (fun _ _ => tick_nonneg _) hi)
    simp [tick, hpi]
    split <;> norm_num

lemma safe_each (s : Finset ι) (p : ι → Ω → Prop)
    (h : ∀ i ∈ s, Safe (p i) a) :
    Safe (fun w => ∀ i ∈ s, p i w) (s.card * a) := by
  simpa using safe_all s p (fun _ => a) h

lemma Safe.choose [Nonempty Ω] (h : Safe P a) (ha : a < 1) : ∃ w, P w := by
  by_contra! hh
  have : prob (fun w => ¬P w) = 1 := by simp [prob, hh]
  exact ha.not_ge (this ▸ h)

end Erdos749.Trellis
