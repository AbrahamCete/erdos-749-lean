import Erdos749.MixedChart

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
Enumerate the possible responses, not the histories. Even allowing a
response to depend on the sampled history, the entropy of all responses
can be paid out of the exponential avoidance bound.
-/

variable {M k s q b : ℕ} {F : Finset ℕ}

def flag (P : Prop) : ℝ := if P then 1 else 0

lemma flag_nn (P : Prop) : 0 ≤ flag P := by unfold flag; split <;> simp
lemma flag_one {P : Prop} (hp : P) : flag P = 1 := ite_eq_left hp
lemma flag_zero {P : Prop} (hp : ¬P) : flag P = 0 := ite_eq_right hp

lemma union_flag {X : Type} {P : Prop} {S : Finset X} {f : X → ℝ}
    (hn : ∀ i ∈ S, 0 ≤ f i) (h : P → ∃ i ∈ S, 1 ≤ f i) : flag P ≤ ∑ i ∈ S, f i := by
  by_cases hp : P
  · obtain ⟨i,hi,hf⟩ := h hp
    rw [flag_one hp]
    exact hf.trans (single_le_sum hn hi)
  · rw [flag_zero hp]
    exact sum_nonneg hn

def avoids (k M : ℕ) (D F : Finset ℕ) :=
  ∀ n : Fin M, ways D F (M+n.val) < k

def light (M k s : ℕ) (B : ℝ) :=
  ((range M).powersetCard (k*s)).filter fun F => Width.addEnergy F ≤ B * (F.card : ℝ)^2

lemma light_card (M k s : ℕ) (B : ℝ) : (light M k s B).card ≤ M^(k*s) := by
  refine (card_filter_le _ _).trans ?_
  rw [card_powersetCard,card_range]
  exact Nat.choose_le_pow _ _

lemma budget_pos {B : ℝ} (hb : 0 ≤ B) (hk : 0 < k) (s : ℕ) (hq : 0 < q) :
    0 < budget k s q B := by unfold budget; positivity

variable [NeZero q]

lemma avoids_le {hF : F ⊆ range M} (e : Fin k × Fin s ≃ F) (w : Mask (Space k M) q) :
    flag (avoids k M (history w) F) ≤ misses (picks (slots hF e)) w := by
  unfold misses
  split
  next => unfold flag; split <;> simp
  next h =>
    rw [flag_zero]
    intro hh
    apply h
    intro z
    unfold Janson.hit
    exact ite_eq_right (fun hz => (hh z.1).not_ge (word_yields hF e hz))

lemma failure_one {B : ℝ} (hp : 0 < M) (hk : 0 < k) (hs : 0 < s) (hb : 0 ≤ B)
    (hx : F ∈ light M k s B) :
    (univ.expect fun w : Mask (Space k M) q => flag (avoids k M (history w) F)) ≤
    exp (-(M/(4*budget k s q B))) := by
  obtain ⟨hu,hb'⟩ := mem_filter.mp hx
  obtain ⟨hF,hc⟩ := mem_powersetCard.mp hu
  let e : Fin k × Fin s ≃ F := Fintype.equivOfCardEq (by simp [hc])
  have hq : 0 < q := NeZero.pos q
  have ha (z : Words M k s) : (picks (slots hF e) z).Nonempty :=
    card_pos.mp (hk.trans_eq (card_picks _ z).symm)
  have he : 0 < Janson.total (picks (slots hF e)) q := by rw [total_picks]; positivity
  have hc' := budgeted (q := q) hk hs (slots_bound hF e) (energy_test hc hb')
  have hf := avoidance _ ha he (budget_pos hb hk s hq) hc'
  refine (expect_le_expect (s := univ) (fun w _ => avoids_le (q := q) (hF := hF) e w)).trans ?_
  convert hf using 1
  congr!

def defect (M k s : ℕ) (B : ℝ) (D : Finset ℕ) :=
  ∃ F ∈ light M k s B, avoids k M D F

theorem failure {B : ℝ} (hp : 0 < M) (hk : 0 < k) (hs : 0 < s) (hb : 0 ≤ B) :
    (univ.expect fun w : Mask (Space k M) q => flag (defect M k s B (history w))) ≤
      (M:ℝ)^(k*s) * exp (-(M/(4*budget k s q B))) := by
  let f (w : Mask (Space k M) q) (F : Finset ℕ) := flag (avoids k M (history w) F)
  have he (w : Mask (Space k M) q) :
      flag (defect M k s B (history w)) ≤ ∑ F ∈ light M k s B, f w F := by
    apply union_flag (fun _ _ => flag_nn _)
    rintro ⟨F,hF,h⟩
    exact ⟨F,hF,(flag_one h).ge⟩
  refine (expect_le_expect fun w _ => he w).trans ?_
  rw [expect_sum_comm]
  refine (sum_le_sum (fun _ h => failure_one (q := q) hp hk hs hb h)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast light_card M k s B) (exp_pos _).le

end Erdos749.Mixed
