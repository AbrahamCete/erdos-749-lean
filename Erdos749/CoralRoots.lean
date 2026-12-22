import Erdos749.CoralShadePair

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

/-- Eliminate a reflected line. The one exceptional translate can
only occur when both axes reverse. -/
def test (a b : Prop) [Decidable a] [Decidable b] (u v x : F) :=
  x ≠ 0 ∧ 1-x ≠ 0 ∧
  (if a then u/x else x/u) + (if b then v/(1-x) else (1-x)/v) = 1

lemma roots (a b : Prop) [Decidable a] [Decidable b] {u v : F} (hu : u ≠ 0)
    (hv : v ≠ 0) (hex : ¬ a → ¬ b → u = 1 → v = 1 → False) :
    ∃ r s : F, ∀ x, test a b u v x → x*(r-x) = s := by
  by_cases ha : a <;> by_cases hb : b
  · refine ⟨1+u-v,u,?_⟩
    rintro x ⟨hx,hy,h⟩
    simp only [ite_eq_left ha,ite_eq_left hb] at h
    field_simp at h
    linear_combination -h
  · refine ⟨1-v,-u*v,?_⟩
    rintro x ⟨hx,hy,h⟩
    simp only [ite_eq_left ha,ite_eq_right hb] at h
    field_simp at h
    linear_combination h
  · refine ⟨1+u,u-u*v,?_⟩
    rintro x ⟨hx,hy,h⟩
    simp only [ite_eq_right ha,ite_eq_left hb] at h
    field_simp at h
    linear_combination h
  · refine ⟨u*(v-1)/(v-u),0,?_⟩
    rintro x ⟨hx,hy,h⟩
    simp only [ite_eq_right ha,ite_eq_right hb] at h
    field_simp at h
    have H : x*(v-u) = u*(v-1) := by linear_combination h
    have hn : v-u ≠ 0 := by
      intro he
      rw [he,mul_zero] at H
      have hh := sub_eq_zero.mp ((mul_eq_zero.mp H.symm).resolve_left hu)
      exact hex ha hb ((sub_eq_zero.mp he).symm.trans hh) hh
    rw [← H,mul_div_cancel_right₀ _ hn,sub_self,mul_zero]

lemma two {α : Type} (X : Finset α) (f : α → F) (hf : Set.InjOn f (↑X : Set α))
    (r s : F) (he : ∀ x ∈ X, f x * (r - f x) = s) : X.card ≤ 2 := by
  rcases X.eq_empty_or_nonempty with h|⟨x,hx⟩
  · simp [h]
  rw [← card_image_of_injOn hf]
  have hs : X.image f ⊆ {f x,r-f x} := by
    intro w hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    have h : (f y - f x)*(f y - (r - f x)) = 0 := by
      linear_combination he x hx - he y hy
    simpa [sub_eq_zero] using mul_eq_zero.mp h
  exact (card_le_card hs).trans ((card_insert_le ..).trans (by simp))

namespace Cyclic
variable (c : Cyclic m R)

lemma signs (a j : Bool) (x u : ZMod R) :
    c.w (flip j (u-x)) =
      if a = j then c.w (flip a u) / c.w (flip a x) else
        c.w (flip a x) / c.w (flip a u) := by
  by_cases h : a = j
  · rw [ite_eq_left h,h,sub_eq_add_neg,flip_add,flip_neg,c.add,c.neg,div_eq_mul_inv]
  · have he : flip j (u-x) = flip a (x-u) := by
      cases a <;> cases j <;> simp_all [flip]
    rw [ite_eq_right h,he,sub_eq_add_neg,flip_add,flip_neg,c.add,c.neg,div_eq_mul_inv]

end Cyclic

end Erdos749.Coral
