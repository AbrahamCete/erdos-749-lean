import Erdos749.ApexSupply
import Erdos749.FiniteTable

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

open Packets

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

variable {a₁ a₂ b₁ b₂ : ℕ}

abbrev Script := V → V → ℝ
def product (X T : V) : Script := fun F H => Marked.test X F * Marked.test T H

/-- Bidegree in vertex bits and absence bits. Coefficients are arbitrary
real numbers and no bound is imposed on the number of terms. -/
inductive Low (n a b : ℕ) : Script → Prop
  | basic {X T : V} (hx : X ⊆ range n) (ht : T ⊆ range n)
      (hu : X.card ≤ a) (hv : T.card ≤ b) : Low n a b (product X T)
  | add {f g} : Low n a b f → Low n a b g → Low n a b (f+g)
  | scale {f} (c : ℝ) : Low n a b f → Low n a b (c • f)

variable {f g : Script}

lemma Low.mono (h : Low n a b f) (ha : a ≤ i) (hb : b ≤ j) : Low n i j f := by
  induction h with
  | basic hx ht hu hv => exact basic hx ht (hu.trans ha) (hv.trans hb)
  | add _ _ h₁ h₂ => exact h₁.add h₂
  | scale c _ he => exact he.scale c

lemma test_mul (X Y F) :
    Marked.test X F * Marked.test Y F = Marked.test (X ∪ Y) F := by
  simp only [Marked.test,union_subset_iff]
  split_ifs <;> first | ring1 | tauto

lemma product_mul (X T Y U) :
    product X T * product Y U = product (X ∪ Y) (T ∪ U) := by
  ext F H
  simp only [Pi.mul_apply,product,← test_mul]
  ring

lemma Low.mul (h : Low n a₁ b₁ f) (k : Low n a₂ b₂ g) :
    Low n (a₁+a₂) (b₁+b₂) (f*g) := by
  induction h with
  | add _ _ h₁ h₂ => rw [add_mul];exact h₁.add h₂
  | scale c _ h₁ => rw [smul_mul_assoc];exact h₁.scale c
  | basic hx ht hu hv =>
    induction k with
    | add _ _ h₁ h₂ => rw [mul_add];exact h₁.add h₂
    | scale c _ h₁ => rw [mul_smul_comm];exact h₁.scale c
    | basic hy hs hw hz =>
      rw [product_mul]
      exact basic (union_subset hx hy) (union_subset ht hs)
        ((card_union_le _ _).trans (Nat.add_le_add hu hw))
        ((card_union_le _ _).trans (Nat.add_le_add hv hz))

lemma Low.one (n a b) : Low n a b 1 := by
  have hh : (1:Script) = product ∅ ∅ := by ext F H; simp [product,Marked.test]
  rw [hh]
  exact basic (empty_subset _) (empty_subset _) (by simp) (by simp)

lemma Low.square (h : Low n a b f) : Low n (2*a) (2*b) (f^2) := by
  rw [two_mul,two_mul,sq]
  exact h.mul h

def actual (n : ℕ) (f : Script) : M := fun F => f F (holes F n)
def clear (f : Script) : M := fun F => f F ∅

lemma actual_basic (ht : T ⊆ range n) (X) :
    actual n (product X T) = vacant T X := by
  ext F
  have he : T ⊆ holes F n ↔ Omit T F := by
    constructor
    · intro h m hm i hi j hj hh
      exact (mem_sdiff.mp (h hm)).2 (mem_support.mpr ⟨i,hi,j,hj,hh⟩)
    intro h m hm
    refine mem_sdiff.mpr ⟨ht hm,?_⟩
    intro hg
    obtain ⟨i,hi,j,hj,hij⟩ := mem_support.mp hg
    exact h _ hm _ hi _ hj hij
  simp only [actual,product,Marked.test,vacant,he]
  split_ifs <;> first | ring1 | tauto

lemma clear_basic (X T) : clear (product X T) = if T = ∅ then Marked.test X else 0 := by
  ext F
  by_cases hh : T=∅ <;> simp [clear,product,hh,Marked.test]

end Erdos749.Moment.Apex
