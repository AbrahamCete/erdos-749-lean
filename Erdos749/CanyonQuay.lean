import Erdos749.CanyonShield

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Canyon
open Trellis Reef
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q R M N : ℕ}

variable {I : Type} [Fintype I] {q T : ℝ} {β : Book I B q}
  {X : I → Finset (ZMod P)} {F : I → Finset (ZMod R)}

lemma Resident.size {Y : Finset ℕ} (h : Resident (2*m) B Y) : Y.card ≤ (B+1)*4^m := by
  have hh := h.fiber (a:=0) (P:=1) (by simp) 0 0
  have hc : Trellis.cell Y (wanted 1 0) 0 = Y := by
    ext x; simp [Trellis.mem_cell,Subsingleton.elim (wanted 1 0 x) 0]
  rw [hc,Nat.sub_zero,pow_mul] at hh
  exact hh

lemma initial (β : Book I B q) (X : I → Finset (ZMod P)) (hp : 0 < P) (d h : ℕ) :
    Shield β X d h 0 (baseCost q B h) := by
  have hq := β.rate
  have hh := zero_lt_one.trans_le hq
  refine ⟨by rwa [pow_zero],le_rfl,?_⟩
  intro i
  apply (left_le ..).trans
  rw [before (Nat.zero_le _),Nat.sub_zero]
  have hsize : ((β.Y i).card:ℝ) ≤ (B+1:ℝ)*4^(β.m i) := by exact_mod_cast (β.old i).size
  apply hsize.trans
  apply le_add_of_nonneg_of_le (by unfold floorCost;positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact (le_mul_of_one_le_right (by positivity) hq).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

variable [NeZero P] [NeZero R]

lemma left_down (X : Finset (ZMod P)) (U : Finset (ZMod (P*R)))
    (hs : ∀ x ∈ U, low P R x ∈ X) (Y : Finset ℕ) (z : ℕ) :
    left U Y z ≤ left X Y z := by
  rw [left_size,left_size]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro y hy
  obtain ⟨hy,he⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨hy,by simpa only [wanted,low_back] using hs _ he⟩

/-- An exceptional, even completely uncontrolled, extension. It can cost
its whole width in the pool, but it does not change the final floor. -/
theorem Shield.skip (hc : Shield β X d h a T) (hl : 16^u ≤ R)
    {U : I → Finset (ZMod (P*R))} (hs : ∀ i x, x ∈ U i → low P R x ∈ X i) :
    Shield β U d h (a+u) (4^u*T) := by
  refine ⟨by rw [pow_add]; exact Nat.mul_le_mul hc.extent hl,
    hc.pool.trans (le_mul_of_one_le_left hc.nonneg (one_le_pow₀ (by norm_num))),?_⟩
  intro i
  apply ((left_down _ _ (hs i) _ _).trans (hc.stay i)).trans
  rw [mul_comm _ T,mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (spent ..) hc.nonneg) _

lemma Shield.ignore (hc : Shield β X d h a T) (hl : 16^u ≤ R) (w : ZMod P → ZMod R) :
    Shield β (fun i => wheel (X i) (F i) w) d h (a+u) (4^u*T) :=
  hc.skip hl (fun _ _ h => (in_rows.mp (in_wheel.mp h)).1)

end Erdos749.Canyon
