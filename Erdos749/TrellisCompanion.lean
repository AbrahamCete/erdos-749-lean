import Erdos749.TrellisGate

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped BigOperators
open Function
variable {K : Type} [Field K] [Fintype K] {p : ℕ} {A B : Finset (Finset (Deck K))}

set_option exponentiation.threshold 21000

theorem simultaneous (hp : 9 ≤ p) (hK : Fintype.card K = p)
    (h2 : (2 : K) ≠ 0) (h : Lists p A B) (r : Finset (Deck K) → ℝ)
    (hr : ∀ s ∈ A ∪ B, Gate p (limit 1125) (rate p s) (r s)) :
    ∃ D : Finset (Deck K), D.card = p^2500 ∧
      Bound D D (limit 750 * limit 625 * limit 1125) ∧
      ∀ s ∈ A ∪ B, ∀ t, (mixed s D t : ℝ) ≤ r s := by
  obtain ⟨L, hL⟩ := prepare hp hK h
  let T := (A ∪ B) ×ˢ (univ : Finset (Deck K))
  have hT : T.card ≤ p^20001 := by
    unfold T
    rw [card_product, card_univ, deck_card, hK]
    exact (Nat.mul_le_mul_right _ (h.total (le_trans (by decide : 2 ≤ 9) hp))).trans_eq
      (pow_add p 15001 5000).symm
  obtain ⟨w, hw⟩ := together hp (Nat.cast_pos.mpr (limit_pos 1125)) T hT
    (fun st w => (mixed st.1 (L.layer w) st.2 : ℝ))
    (fun st => rate p st.1) (fun st => r st.1)
    (fun st hs => hL _ (mem_product.mp hs).1 _)
    (fun st hs => hr _ (mem_product.mp hs).1)
  exact ⟨L.layer w, (L.card w).trans (congrArg (· ^ 2500) hK), L.cap h2 w w,
    fun s hs t => hw (s,t) (by simp only [T, mem_product, hs, mem_univ, and_self])⟩

def tier (p : ℕ) (b : ℝ) (s : Finset (Deck K)) :=
  if s.card ≤ p^2499 then 6+20002*b
  else (6+20002*b) * log p / log (log p)

omit [Field K] [Fintype K] in
lemma tier_gate (hp : 9 ≤ p) (b : ℝ) {s : Finset (Deck K)} (hs : s.card ≤ p^2500) :
    Gate p b (rate p s) (tier p b s) := by
  have hp0 := lt_of_lt_of_le (by decide : 0 < 9) hp
  have hp' : (9 : ℝ) ≤ p := by exact_mod_cast hp
  rw [rate_eq hp0, tier]
  split_ifs with h
  · apply (Gate.rare hp').weaken _ le_rfl
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine max_le le_rfl ?_
    have : 0 < (p : ℝ) := by exact_mod_cast hp0
    rw [div_le_div_iff₀ (by positivity) this, one_mul]
    exact_mod_cast (Nat.mul_le_mul_right p h).trans_eq (pow_succ p 2499).symm
  · apply (Gate.ordinary hp').weaken _ le_rfl
    have hh : max (1/(p : ℝ)) (s.card / (p : ℝ)^2500) ≤ 1 := by
      exact max_le (div_le_one_of_le₀ (by linarith) (by linarith))
        (div_le_one_of_le₀ (by exact_mod_cast hs) (by positivity))
    linarith

/-- Two-tier companions: a genuinely constant bound against the small list
together with logarithmic-over-loglog control against the square-root list. -/
theorem companion (hp : 9 ≤ p) (hK : Fintype.card K = p)
    (h2 : (2 : K) ≠ 0) (hA : A.card ≤ p^200) (hB : B.card ≤ p^15000)
    (ha : ∀ s ∈ A, s.card ≤ p^2500) (hb : ∀ s ∈ B, s.card ≤ p^2470) :
    ∃ D : Finset (Deck K), D.card = p^2500 ∧
      Bound D D (limit 750 * limit 625 * limit 1125) ∧
      (∀ s ∈ A ∪ B, ∀ t, (mixed s D t : ℝ) ≤
        (6+20002*(limit 1125 : ℝ)) * log p / log (log p)) ∧
      (∀ s ∈ A ∪ B, s.card ≤ p^2499 → ∀ t, (mixed s D t : ℝ) ≤
        6+20002*(limit 1125 : ℝ)) := by
  have hp1 := le_trans (by decide : 1 ≤ 9) hp
  have hh : Lists p A B := ⟨hA,hB, fun s hs => (ha s hs).trans
    (Nat.pow_le_pow_right hp1 (by decide)), hb⟩
  have he : ∀ s ∈ A ∪ B, s.card ≤ p^2500 := by
    intro s hs
    exact (mem_union.mp hs).elim (ha s)
      (fun h => (hb s h).trans (Nat.pow_le_pow_right hp1 (by decide)))
  obtain ⟨D,hD,hc,ht⟩ := simultaneous hp hK h2 hh (tier p (limit 1125))
    (fun s hs => tier_gate hp _ (he s hs))
  refine ⟨D,hD,hc,?_,?_⟩
  · intro s hs t
    refine (ht s hs t).trans ?_
    unfold tier
    split_ifs
    · have hq := log_large (by exact_mod_cast hp : (9 : ℝ) ≤ p)
      rw [le_div_iff₀ (log_pos hq)]
      exact mul_le_mul_of_nonneg_left (log_le_self (zero_le_one.trans hq.le))
        (add_nonneg (by norm_num) (mul_nonneg (by norm_num) (Nat.cast_nonneg _)))
    · exact le_rfl
  · intro s hs hm t
    simpa only [tier, ite_eq_left hm] using ht s hs t

end Erdos749.Trellis
