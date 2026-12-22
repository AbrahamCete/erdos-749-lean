import Erdos749.SoundRail

/-! No assumption that an old integer evaluates correctly at a later
place. Fixing its lifted quotient places it in an interval. Within that
interval one congruence and one auxiliary test suffice. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators

lemma slices {α β : Type*} {T : Finset α} {U : Finset β} {k c : ℕ}
    (f : α → β) (hf : ∀ i ∈ T, f i ∈ U)
    (h : ∀ V : Finset α, V ⊆ T → (∀ i ∈ V, ∀ j ∈ V, f i = f j) → #V * k ≤ c) :
    #T * k ≤ #U * c := by
  let G (j : β) := {i ∈ T | f i = j}
  calc
    _ ≤ #(U.biUnion G) * k := by
      exact Nat.mul_le_mul_right k (card_le_card fun i hi =>
        mem_biUnion.mpr ⟨_,hf i hi,mem_filter.mpr ⟨hi,rfl⟩⟩)
    _ ≤ (∑ j ∈ U, #(G j)) * k := Nat.mul_le_mul_right _ card_biUnion_le
    _ = ∑ j ∈ U, #(G j) * k := sum_mul ..
    _ ≤ ∑ _ ∈ U, c := sum_le_sum fun j _ =>
      h _ (filter_subset _ _) fun _ hi _ hl => (mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm
    _ = _ := by simp

variable {p M k y z a : ℕ}

lemma reach (hk : 0 < k) (hay : a ≤ y) (hyz : y ≤ z) (hz : z < a+M*p)
    (he : y ≡ z [MOD M*k]) :
    ∃ i < run p k, i < p ∧ z = y + M*k*i := by
  have hm : 0 < M := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hz
    omega
  obtain ⟨i,hi⟩ := (Nat.modEq_iff_dvd' hyz).mp he
  have hlt : M * (k*i) < M * p := by rw [← mul_assoc,← hi]; omega
  have hic := lt_of_mul_lt_mul_left hlt (by omega)
  refine ⟨i,?_,?_,by omega⟩
  · exact lt_of_mul_lt_mul_left (hic.trans (run_cover p hk)) (by omega)
  · exact (Nat.le_mul_of_pos_left i hk).trans_lt hic

variable [Fact p.Prime] {B : Finset (ZMod p)} {T : Finset ℕ}

theorem aperture (hk : 0 < k) (hn : ((M*k:ℕ) : ZMod p) ≠ 0)
    (hb : Flat B (M*k) k) (τ : ZMod p)
    (hr : ∀ i ∈ T, a ≤ i ∧ i < a+M*p ∧ (i:ZMod p) - τ ∈ B)
    (he : ∀ i ∈ T, ∀ j ∈ T, i ≡ j [MOD M*k]) :
    #T * k ≤ 5 * #B := by
  rcases T.eq_empty_or_nonempty with h|h
  · simp [h]
  let m := T.min' h
  have hm := T.min'_mem h
  have hi (i : ℕ) (hi : i ∈ T) := reach hk (hr m hm).1 (T.min'_le i hi)
    (hr i hi).2.1 (he m hm i hi)
  apply le_trans _ (hb ((m:ZMod p)-τ))
  apply Nat.mul_le_mul_right
  refine card_le_card_of_injOn (fun i : ℕ => (i:ZMod p)-τ) ?_ ?_
  · intro i hmem
    refine mem_inter.mpr ⟨(hr i hmem).2.2,?_⟩
    obtain ⟨u,hu,_,he⟩ := hi i hmem
    refine mem_image.mpr ⟨u,mem_range.mpr hu,?_⟩
    dsimp only
    rw [he,Nat.cast_add,Nat.cast_mul (M*k)]
    abel
  · intro i hmem j hj hEq
    obtain ⟨u,_,hu,eu⟩ := hi i hmem
    obtain ⟨v,_,hv,ev⟩ := hi j hj
    have hh : (i:ZMod p) = (j:ZMod p) := sub_left_injective hEq
    rw [eu,ev,Nat.cast_add,Nat.cast_add,Nat.cast_mul (M*k),Nat.cast_mul (M*k)] at hh
    have he := mul_left_cancel₀ hn (add_left_cancel hh)
    have huv := ((ZMod.natCast_eq_natCast_iff ..).mp he).eq_of_lt_of_lt hu hv
    rw [eu,ev,huv]

end Erdos749.Sound
