import Erdos749.CoralLocal

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

open Orchard

lemma choose_event {α : ℕ → Type} [∀ i, Nonempty (α i)] {P : ∀ i, α i → Prop}
    (h : ∀ᶠ i in W, ∃ a : α i, P i a) :
    ∃ a : ∀ i, α i, ∀ᶠ i in W, P i (a i) := by
  have he (i : ℕ) : ∃ a : α i, (∃ x : α i, P i x) → P i a := by
    by_cases h : ∃ x : α i, P i x
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨Classical.arbitrary _,fun h' => (h h').elim⟩
  choose a ha using he
  exact ⟨a,h.mono fun i hi => ha i hi⟩

lemma circle (hm : 0 < m) :
    ∃ X : Finset F, X.card = 3^m-1 ∧ ∀ x : F, x ∈ X ↔ x ≠ 0 ∧ x ∈ cell 3 m := by
  obtain ⟨hf,hc⟩ := cell_size 3 hm
  let := Fintype.ofFinite (cell 3 m)
  let Y := univ.image (Subtype.val : cell 3 m → F)
  have he (x : F) : x ∈ Y ↔ x ∈ cell 3 m := by
    constructor
    · intro h; obtain ⟨x,-,rfl⟩ := mem_image.mp h; exact x.property
    · intro h; exact mem_image.mpr ⟨⟨x,h⟩,mem_univ _,rfl⟩
  refine ⟨Y.erase 0, ?_,fun x => by rw [mem_erase,he]⟩
  rw [card_erase_of_mem ((he _).mpr (Subfield.zero_mem _))]
  unfold Y
  rw [card_image_of_injective _ Subtype.val_injective,card_univ,← Nat.card_eq_fintype_card,hc]

lemma shade {ι : Type} [Fintype ι] (hm : 0 < m) (hd : 0 < d) (f : ι → F → F)
    (h : ∀ j, ∀ x ∈ cell 3 (m*d), f j x ∈ cell 3 m) :
    ∃ (X : Finset F) (z : ι → F), 3^(m*d)-1 ≤ X.card * (3^m)^Fintype.card ι ∧
      ∀ x ∈ X, x ≠ 0 ∧ x ∈ cell 3 (m*d) ∧ ∀ j, f j x = z j := by
  obtain ⟨hf,hc⟩ := cell_size 3 hm
  let := Fintype.ofFinite (cell 3 m)
  obtain ⟨Y,hy,he⟩ := circle (Nat.mul_pos hm hd)
  let key (x : F) (j : ι) : cell 3 m := if hx : x ∈ cell 3 (m*d) then ⟨f j x,h _ x hx⟩ else 0
  let Z (z : ι → cell 3 m) := Y.filter (fun x => key x = z)
  obtain ⟨z,-,hz⟩ := exists_max_image univ (fun z => (Z z).card) univ_nonempty
  refine ⟨Z z,fun j => (z j).val,?_,?_⟩
  · have hs : Y.card = ∑ z, (Z z).card := card_eq_sum_card_fiberwise
      (f := key) (t := univ) (fun _ _ => mem_univ _)
    rw [← hy,hs,mul_comm]
    apply (sum_le_sum hz).trans
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fun,← Nat.card_eq_fintype_card,hc]
  · intro x hx
    obtain ⟨hx',hg⟩ := mem_filter.mp hx
    have hh := (he x).mp hx'
    refine ⟨hh.1,hh.2,fun j => ?_⟩
    simpa [key,hh.2] using congrArg Subtype.val (congrFun hg j)

namespace Pattern
variable (p : Pattern d n)

abbrev Tip := Σ i, Fin (p.width i)

lemma tips : d = 2*Fintype.card p.Tip := by
  rw [Fintype.card_sigma]; simpa using p.room

def snap (m u : ℕ) (x : F) : F := x ^ (p.back u).eval ((3:ℤ)^m)

lemma snap_cell {x : F} (h : x ∈ cell 3 (m*d)) (u : ℕ) :
    p.snap m u x ∈ cell 3 (m*d) := Subfield.zpow_mem _ h _

lemma snap_lift (q : Pace) {x : ℕ → F} (hx : lift x ≠ 0) (u : ℕ) :
    lift (fun i => p.snap (q.step i) u (x i)) = p.view q u (lift x) :=
  (q.action_lift hx _).symm

end Pattern

end Erdos749.Coral
