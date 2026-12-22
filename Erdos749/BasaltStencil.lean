import Erdos749.BasaltFrame

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

variable {p : ℕ → ℕ}

/-- Only the number of possible positive differences in the fibres is
charged. No comparisons between the maps used at different scales. -/
def Stencil (F : Finset ℕ) (p : ℕ → ℕ) (S : Finset ℕ) :=
  ∀ x ∈ F, ∀ y ∈ F, x < y → p x = p y → y-x ∈ S

lemma Stencil.subset (h : Stencil F p S) (hs : G ⊆ F) : Stencil G p S :=
  fun x hx y hy => h x (hs hx) y (hs hy)

def pairs (F : Finset ℕ) (p : ℕ → ℕ) :=
  (F ×ˢ F).filter fun z => p z.1 = p z.2

lemma pairs_lower (F : Finset ℕ) (p : ℕ → ℕ) :
    F.card^2 ≤ (F.image p).card * (pairs F p).card := by
  let R (i : ℕ) := F.filter fun a => p a = i
  have he : F.card = ∑ i ∈ F.image p, (R i).card :=
    card_eq_sum_card_fiberwise (fun i hi => mem_image_of_mem _ hi)
  have hc : (pairs F p).card = ∑ i ∈ F.image p, (R i).card^2 := by
    have H := card_eq_sum_card_fiberwise (s := pairs F p) (t := F.image p)
      (f := fun z => p z.1)
      (fun z hz => mem_image_of_mem _ (mem_product.mp (mem_filter.mp hz).1).1)
    rw [H]
    apply sum_congr rfl
    intro i hi
    rw [pow_two,← card_product]
    congr 1
    ext ⟨x,y⟩
    simp only [mem_filter,pairs,mem_product,R]
    grind
  rw [hc,he]
  simpa using sum_mul_sq_le_sq_mul_sq (F.image p) (fun _ => 1) (fun i => (R i).card)

def hits (F : Finset ℕ) (d : ℕ) := F.filter fun x => 0 < d ∧ x+d ∈ F

lemma pairs_upper (h : Stencil F p S) :
    (pairs F p).card ≤ F.card + 2 * ∑ d ∈ S, (hits F d).card := by
  let g (d : ℕ) := (hits F d).image (fun x => (x,x+d)) ∪
    (hits F d).image (fun x => (x+d,x))
  have hs : pairs F p ⊆ F.image (fun x => (x,x)) ∪ S.biUnion g := by
    rintro ⟨x,y⟩ hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨hx,hy⟩ := mem_product.mp hx
    change p x = p y at he
    rcases lt_trichotomy x y with hxy|rfl|hyx
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,h x hx y hy hxy he,
        mem_union_left _ (mem_image.mpr ⟨x,mem_filter.mpr
          ⟨hx,by omega,by rwa [Nat.add_sub_of_le hxy.le]⟩,by simp [Nat.add_sub_of_le hxy.le]⟩)⟩)
    · exact mem_union_left _ (mem_image_of_mem _ hx)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨_,h y hy x hx hyx he.symm,
        mem_union_right _ (mem_image.mpr ⟨y,mem_filter.mpr
          ⟨hy,by omega,by rwa [Nat.add_sub_of_le hyx.le]⟩,by simp [Nat.add_sub_of_le hyx.le]⟩)⟩)
  refine (card_le_card hs).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le ?_))
  rw [Finset.mul_sum]
  exact (card_biUnion_le ..).trans (sum_le_sum (by
    intro d hd; rw [two_mul];exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)))

end Erdos749.Basalt
