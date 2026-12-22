import Erdos749.InletShip

/-! Sliding and absolute volume bounds from the ordinary peak. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

lemma volume {T U : Finset ℕ} (ht : T ⊆ X)
    (hu : ∀ x ∈ T, ∀ y ∈ T, x+y ∈ U) (hc : ∀ t, sumRep (↑X) t ≤ n) :
    #T^2 ≤ #U*n := by
  have hh : T ×ˢ T ⊆ U.biUnion (hauls X) := by
    rintro ⟨x,y⟩ h
    obtain ⟨hx,hy⟩ := mem_product.mp h
    exact mem_biUnion.mpr ⟨_,hu _ hx _ hy,haul (ht hx) (ht hy) rfl⟩
  rw [sq,← card_product]
  exact (card_le_card hh).trans (card_biUnion_le.trans
    (sum_le_card_nsmul _ _ _ fun t _ => (count_hauls _ _).le.trans (hc t)))

lemma absolute (hy : ∀ y ∈ Y, y < w) (hc : ∀ t, sumRep (↑Y) t ≤ n) :
    #Y^2 ≤ 2*w*n := by
  simpa only [card_range] using volume (T:=Y) (U:=range (2*w)) (X:=Y) Subset.rfl
    (fun x hx y hy' => mem_range.mpr (by have := hy x hx; have := hy y hy'; omega)) hc

lemma local_volume (P K t : ℕ) (hX : ∀ t, sumRep (↑X) t ≤ n) :
    #(board X P K t)^2 ≤ (6*K+1)*n := by
  let U := Icc (2*(t/P)-6*K) (2*(t/P))
  have hu (x : ℕ) (hx : x ∈ board X P K t) : t/P-3*K ≤ x ∧ x ≤ t/P :=
    mem_Icc.mp (mem_inter.mp hx).2
  have hv := volume (U:=U) (T:=board X P K t) inter_subset_left
    (fun x hx y hy => mem_Icc.mpr (by have := hu x hx; have := hu y hy; omega)) hX
  exact hv.trans (Nat.mul_le_mul_right _ (by rw [show U = _ from rfl,Nat.card_Icc]; omega))

end Erdos749.Inlet
