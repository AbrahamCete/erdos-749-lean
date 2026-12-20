import Erdos749.ExposureFeasibility

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Octa

/-! The degree-eight functional is *not* the independent product.
We halve precisely the degree-eight monomials consisting of four
strict pairs at a common target. The following modules prove that this
signed functional is positive on squares of all degree-four polynomials. -/

abbrev V := Finset ℕ
abbrev M := V → ℝ

variable {S X Y U : V} {n i : ℕ}

def wt (a : Coin) (X : V) := ∏ x ∈ X, a.p x
def blank (a : Coin) (X : V) := ∏ x ∈ X, (1-a.p x)

lemma wt_pos (a : Coin) (X : V) : 0 ≤ wt a X := prod_nonneg fun _ _ => a.pos _

def four (S : V) := S.powerset.filter fun X => X.card ≤ 4

lemma in_four : X ∈ four S ↔ X ⊆ S ∧ X.card ≤ 4 := by simp [four]

lemma ends_card (h : U ⊆ slots n) : (ends n U).card = 2*U.card := by
  rw [ends,card_union_of_disjoint (Exposure.left_away h h),card_image_of_injOn (Exposure.images h)]
  omega

def Balanced (Z : V) := ∃ n U, U ⊆ slots n ∧ U.card = 4 ∧ Z = ends n U

lemma Balanced.card (h : Balanced U) : U.card = 8 := by
  obtain ⟨_,_,hs,hc,rfl⟩ := h
  rw [ends_card hs,hc]

lemma Balanced.split (h : Balanced (X ∪ Y)) (hx : X.card ≤ 4) (hy : Y.card ≤ 4) :
    X.card = 4 ∧ Y.card = 4 ∧ Disjoint X Y := by
  have hh := h.card
  have hc := card_union_le X Y
  rw [← card_union_eq_card_add_card]
  omega

def kernel (a : Coin) (X : V) := if Balanced X then wt a X / 2 else wt a X

def E (a : Coin) (S : V) : M →ₗ[ℝ] ℝ where
  toFun f := ∑ F ∈ S.powerset, Marked.invert S (kernel a) F * f F
  map_add' := by intros; simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' := by
    intro c f
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma cong (a : Coin) {f g : M} (h : ∀ F ⊆ S, f F = g F) : E a S f = E a S g :=
  sum_congr rfl fun F hF => by rw [h _ (mem_powerset.mp hF)]

lemma read (a : Coin) (h : U ⊆ S) : E a S (Marked.test U) = kernel a U :=
  Marked.marginal h _

lemma constant (a : Coin) (S : V) (x : ℝ) : E a S (fun _ => x) = x := by
  have ht : (fun _ : V => x) = x • Marked.test ∅ := by ext; simp [Marked.test]
  rw [ht,map_smul,read a (empty_subset _),kernel,ite_eq_right
    (show ¬Balanced ∅ from fun h => by simpa using h.card)]
  simp [wt]

lemma read_mul (a : Coin) (hx : X ⊆ S) (hy : Y ⊆ S) :
    E a S (Marked.test X * Marked.test Y) = kernel a (X ∪ Y) := by
  rw [← read a (union_subset hx hy)]
  apply cong
  intro F _
  simp only [Pi.mul_apply,Marked.test,union_subset_iff]
  split_ifs <;> first | ring1 | tauto

def edge (a : Coin) (X Y : V) := if Balanced (X ∪ Y) then wt a X * wt a Y / 2 else 0

lemma edge_symm (a : Coin) (X Y : V) : edge a X Y = edge a Y X := by
  unfold edge
  rw [union_comm,mul_comm]

lemma edge_pos (a : Coin) (X Y : V) : 0 ≤ edge a X Y := by
  unfold edge
  split_ifs
  · exact div_nonneg (mul_nonneg (wt_pos a X) (wt_pos a Y)) (by norm_num)
  · exact le_rfl

lemma kernel_union (a : Coin) (hx : X ∈ four S) (hy : Y ∈ four S) :
    kernel a (X ∪ Y) = wt a (X ∪ Y) - edge a X Y := by
  unfold kernel edge
  split_ifs with h
  · unfold wt
    rw [prod_union (h.split (in_four.mp hx).2 (in_four.mp hy).2).2.2]
    ring
  · ring

end Erdos749.Moment.Octa
