import Erdos749.ReedSpread

/-! Product hits from two independent linear label lists. The sampled
coefficients are uniform in the whole ring, not only in its units. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed
open scoped BigOperators

variable {R : Type*} [CommRing R] [Fintype R]

def invertible (R : Type*) [CommRing R] [Fintype R] :=
  (univ : Finset R).filter IsUnit

def proportion {X : Type*} [Fintype X] (S : Finset X) : ℝ := #S / (Fintype.card X : ℝ)

def flag {X : Type*} (S : Finset X) (x : X) : ℝ := if x ∈ S then 1 else 0

lemma flag_nn {X : Type*} (S : Finset X) (x : X) : 0 ≤ flag S x := by
  unfold flag
  split <;> norm_num

lemma prop_pos {X : Type*} [Fintype X] (S : Finset X) : 0 ≤ proportion S := by
  unfold proportion
  positivity

lemma prop_le {X : Type*} [Fintype X] [Nonempty X] (S : Finset X) : proportion S ≤ 1 := by
  rw [proportion, div_le_one (by positivity)]
  exact_mod_cast card_le_univ _

lemma flag_ev {X : Type*} [Fintype X] (S : Finset X) :
    (𝔼 x, flag S x) = proportion S := by
  simp [flag,expect_eq_sum_div_card,proportion]

variable {G : Finset R} {x : R} {s : ℕ}

@[simp] theorem mem_invertible : x ∈ invertible R ↔ IsUnit x := by simp [invertible]

lemma target (hG : G ⊆ invertible R) (c : R) :
    (𝔼 y, flag G (c * y)) = flag (invertible R) c * proportion G := by
  by_cases hc : IsUnit c
  · have hh := Fintype.expect_equiv (Units.mulLeft hc.unit)
      (fun y => flag G (c * y)) (flag G) (fun _ => rfl)
    rw [hh,flag_ev]
    simp [flag,hc]
  · have hn (y : R) : c * y ∉ G :=
      fun h => hc (IsUnit.mul_iff.mp (mem_invertible.mp (hG h))).1
    simp [flag,hc,hn]

lemma target_le (hG : G ⊆ invertible R) (c : R) :
    (𝔼 y, flag G (c * y)) ≤ proportion G := by
  rw [target hG]
  unfold flag
  split <;> simp [prop_pos]

lemma two_targets (hG : G ⊆ invertible R) {i j : Label s}
    (hi : i.Nonempty) (hj : j.Nonempty) (hn : i ≠ j) (c d : R) :
    (𝔼 u, flag G (c * tag u i) * flag G (d * tag u j)) ≤ proportion G ^ 2 := by
  have he := joint hi hj hn (V:=R) fun y => flag G (c*y.1) * flag G (d*y.2)
  refine he.le.trans ?_
  rw [← univ_product_univ,expect_product]
  simp only [← mul_expect, ← expect_mul,pow_two]
  exact mul_le_mul (target_le hG c) (target_le hG d)
    (expect_nonneg fun _ _ => flag_nn _ _) (prop_pos G)

abbrev Input (s : ℕ) (R : Type*) := (Fin s → R) × (Fin s → R)

def prize (G : Finset R) (x : R) (ij : Label s × Label s) (u : Input s R) :=
  flag G (x * tag u.1 ij.1 * tag u.2 ij.2)

lemma prize_ev (hG : G ⊆ invertible R) (hx : IsUnit x)
    {ij : Label s × Label s} (h : ij ∈ tags s ×ˢ tags s) :
    (𝔼 u, prize G x ij u) = proportion (invertible R) * proportion G := by
  have hi := mem_tags.mp (mem_product.mp h).1
  have hj := mem_tags.mp (mem_product.mp h).2
  rw [← univ_product_univ,expect_product]
  calc
    _ = 𝔼 u, flag (invertible R) (tag u ij.1) * proportion G := by
      refine expect_congr rfl fun u _ => ?_
      refine (simple hj (fun y => flag G (x * tag u ij.1 * y))).trans ?_
      rw [target hG]
      simp only [flag,mem_invertible,hx.mul_left_iff]
    _ = _ := by
      rw [← expect_mul,simple hi (flag (invertible R)),flag_ev]

lemma joint_hits (s : ℕ) (hG : G ⊆ invertible R) (hx : IsUnit x) :
    Hits (tags s ×ˢ tags s) (prize G x) (proportion G) (proportion (invertible R)) := by
  refine ⟨prop_pos _,fun _ hi => prize_ev hG hx hi,?_,?_⟩
  · intro ij hij
    have hs (u : Input s R) : (prize G x ij u)^2 = prize G x ij u := by
      unfold prize flag
      split <;> norm_num
    simp only [hs]
    rw [prize_ev hG hx hij]
    exact mul_le_of_le_one_left (prop_pos _) (prop_le _)
  · rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' hn
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    obtain ⟨hi',hj'⟩ := mem_product.mp hij'
    rw [← univ_product_univ,expect_product]
    by_cases he : j = j'
    · have hne : i ≠ i' := fun hh => hn (Prod.ext hh he)
      rw [expect_comm]
      refine expect_le univ_nonempty fun u _ => ?_
      unfold prize
      simp only
      simp_rw [mul_right_comm x _ (tag u j),mul_right_comm x _ (tag u j')]
      exact two_targets hG (mem_tags.mp hi) (mem_tags.mp hi') hne (x * tag u j) (x * tag u j')
    · refine expect_le univ_nonempty fun u _ => ?_
      exact two_targets hG (mem_tags.mp hj) (mem_tags.mp hj') he
        (x * tag u i) (x * tag u i')

end Erdos749.Reed
