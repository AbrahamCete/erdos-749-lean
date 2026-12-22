import Erdos749.BasaltRange

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

lemma Free.cover (ho : Free F n w d r) (hc : ∀ x ∈ F, ∃ u ∈ U, ∃ v ∈ V, x=u+v)
    (hy : Stencil V (fun _ => 0) S) (hs : S.card ≤ 2^(w*r)) :
    2^(n-r+d) < U.card := by
  choose! f hf a ha he using hc
  have hh : Stencil F f S := by
    intro x hx y hy' lt eq
    have hu := he _ hx
    have hv := he _ hy'
    rw [show y-x=a y-a x by omega]
    exact hy _ (ha _ hx) _ (ha _ hy') (by omega) rfl
  exact (ho _ _ hh hs).trans_le (card_le_card (image_subset_iff.mpr hf))

lemma Free.alphabet (ho : Free F n 4 d r) (hc : ∀ x ∈ F, ∃ u ∈ U, ∃ v ∈ V, x=u+v)
    (hv : V.card ≤ 4^r) :
    2^(n-r+d) < U.card := by
  apply ho.cover hc (direction (U := V) (by intro x hx; exact ⟨Nat.zero_le _,by simpa⟩))
  refine card_image_le.trans ?_
  rw [card_product]
  exact (Nat.mul_le_mul hv hv).trans_eq (by
    rw [← pow_add,show 4=2^2 by rfl,← pow_mul]
    congr 1;omega)

def track (q m : ℕ) := (range m).image fun t => q*t

lemma track_y (q m : ℕ) : Stencil (track q m) (fun _ => 0) (track q m) := by
  intro x hx y hy hxy _
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact mem_image.mpr ⟨v-u,mem_range.mpr ((Nat.sub_le ..).trans_lt (mem_range.mp hv)),
    Nat.mul_sub ..⟩

lemma track_size (q r : ℕ) : (track q (4^r)).card ≤ 2^(2*r) := by
  rw [pow_mul]
  exact card_image_le.trans (card_range _).le

theorem Free.lines (ho : Free F n 2 d r) (q : ℕ)
    (hc : ∀ x ∈ F, ∃ u ∈ U, ∃ j < 4^r, x=u+q*j) :
    2^(n-r+d) < U.card := by
  refine ho.cover ?_ (track_y q (4^r)) (track_size q r)
  intro x hx
  obtain ⟨u,hu,j,hj,he⟩ := hc x hx
  exact ⟨u,hu,_,mem_image_of_mem _ (mem_range.mpr hj),he⟩

theorem Free.residues (ho : Free F n 2 d r) (hF : F ⊆ range (4^n)) :
    2^(n-r+d) < (Fault.residues F (n-r)).card := by
  apply ho.lines (4^(n-r))
  intro x hx
  refine ⟨_,mem_image_of_mem _ hx,x/4^(n-r),Nat.div_lt_of_lt_mul ?_,(Nat.mod_add_div ..).symm⟩
  rw [← pow_add]
  exact (mem_range.mp (hF hx)).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

end Erdos749.Basalt
