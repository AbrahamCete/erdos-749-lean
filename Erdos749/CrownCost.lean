import Erdos749.CrownRow

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


def safeDouble (X Y : V) := Zenith.double X Y ∧ ¬ Hook Y X

lemma safe_cost (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (ht : 0 < τ) (hm : ρ ≤ τ^2) :
    Price a N (Zenith.pay a R S safeDouble) (τ*K^7) := by
  apply weigh (κ := τ) (x := σ^2) (y := 1) (Zenith.pay_nn a R S safeDouble)
    _ _ h.kp ht _ (by simp)
  · intro X hx G hg
    apply le_trans _ (h.double_row hr hs hx hg)
    apply sum_le_sum
    intro Y _
    unfold Zenith.pay
    split
    next he => rw [ite_eq_left he.1]
    split <;> simp
  · intro Y hy C hc
    simp only [Zenith.pay,← sum_filter,symmetric a R S _ Y,one_mul]
    exact unhooked h hr hs hy ((filter_subset _ _).trans hc)
      fun _ hx => (mem_filter.mp hx).2.2
  rw [← sq]
  exact (pow_le_of_le_one h.pos.le (h.tiny.trans h.small) (by decide : 2 ≠ 0)).trans
    (h.tiny.trans hm)

def penalty (a : Coin) (R : ℕ) (S X Y : V) :=
  if Hook X Y ∨ Hook Y X then 0 else hot a R S X Y

lemma penalty_nn (a : Coin) (R S X Y) : 0 ≤ penalty a R S X Y := by
  unfold penalty; split
  · exact le_rfl
  exact hot_nn _ _ _ _ _

lemma cover (a : Coin) (R S X Y) :
    penalty a R S X Y ≤ Zenith.pay a R S rare X Y +
      (Zenith.pay a R S safeDouble X Y + Zenith.pay a R S safeDouble Y X) := by
  rw [penalty]
  split
  · exact add_nonneg (Zenith.pay_nn _ _ _ _ _ _) (add_nonneg (Zenith.pay_nn _ _ _ _ _ _) (Zenith.pay_nn _ _ _ _ _ _))
  next h =>
    obtain ⟨hl,hr⟩ := not_or.mp h
    simpa only [Zenith.pay,safeDouble,hl,hr,not_false_eq_true,and_true] using
      (covered_hot a R S X Y)

lemma expense (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (ht : 0 < τ) (hm : ρ ≤ τ^2) (b : M) :
    ∑ X ∈ six N, ∑ Y ∈ six N, |b X*b Y| * penalty a R S X Y ≤
      3*τ*K^7*norm2 a (six N) b := by
  have hh := safe_cost h hr hs ht hm (six N) (six N)
    (subset_refl _) (subset_refl _) b b 1 zero_le_one
  have hu := h.spark hr hs ht hm (six N) (six N)
    (subset_refl _) (subset_refl _) b b 1 zero_le_one
  apply (sum_le_sum fun X (_ : X ∈ six N) => sum_le_sum fun Y (_ : Y ∈ six N) =>
    mul_le_mul_of_nonneg_left (cover a R S X Y) (abs_nonneg (b X*b Y))).trans
  simp only [mul_add,sum_add_distrib]
  conv_lhs => rhs; rhs; rw [sum_comm]
  have he : (∑ X ∈ six N, ∑ Y ∈ six N, |b X*b Y| * Zenith.pay a R S safeDouble X Y) =
      ∑ X ∈ six N, ∑ Y ∈ six N, |b Y*b X| * Zenith.pay a R S safeDouble X Y := by
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (b _) (b _)]
  rw [← he]
  linarith only [hh,hu]

end Erdos749.Moment.Crown
