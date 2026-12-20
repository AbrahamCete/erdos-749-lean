import Erdos749.PrismPack

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Prism

/-! A cyclic panel may have a small set of good vertices. In a product
one good digit suffices, even if it is not the least significant digit. -/

variable {a : ℝ}

structure Mesh (a : ℝ) where
  L : ℕ
  S : Finset ℕ
  F : Finset ℕ
  U : ℕ
  Lpos : 0 < L
  Upos : 0 < U
  a0 : 0 ≤ a
  size : S ⊆ range L
  bad : F ⊆ S
  all : ∀ n, (wide L S n).card ≤ U
  special : ∀ i ∈ S, i ∉ F → ∀ c ≤ 1, ((wide L S (2*i+c)).card:ℝ) ≤ a*U

namespace Mesh

variable (s t : Mesh a)

def tensor : Mesh a where
  L := s.L*t.L
  S := rect s.L s.S t.S
  F := rect s.L s.F t.F
  U := s.U*t.U
  Lpos := Nat.mul_pos s.Lpos t.Lpos
  Upos := Nat.mul_pos s.Upos t.Upos
  a0 := s.a0
  size := rect_lt s.size t.size
  bad := image_mono _ (product_subset_product s.bad t.bad)
  all n := (wide_rect s.size t.L n t.S).trans (Nat.mul_le_mul (s.all _) (t.all _))
  special i hi hf c hc := by
    obtain ⟨⟨x,u⟩,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨hx,hu⟩ := mem_product.mp hx
    have hh := mem_range.mp (s.size hx)
    have h := wide_rect s.size t.L (2*(x+s.L*u)+c) t.S
    rw [split_low,split_target hh] at h
    have ha := s.a0
    refine le_trans (Nat.cast_le.mpr h) ?_
    rw [Nat.cast_mul,Nat.cast_mul]
    by_cases h₁ : x ∈ s.F
    · have h₂ : u ∉ t.F :=
        fun h₂ => hf (mem_image.mpr ⟨(x,u),mem_product.mpr ⟨h₁,h₂⟩,rfl⟩)
      rw [mul_left_comm a]
      exact mul_le_mul (Nat.cast_le.mpr (s.all _)) (t.special u hu h₂ _ (carry hh hh hc))
        (by positivity) (by positivity)
    rw [← mul_assoc]
    exact mul_le_mul (s.special x hx h₁ c hc) (Nat.cast_le.mpr (t.all _))
      (by positivity) (by positivity)

lemma copies (d : ℕ) :
    ∃ r : Mesh a, r.L = s.L^d ∧ r.S.card = s.S.card^d ∧ r.F.card = s.F.card^d ∧
      r.U = s.U^d := by
  induction d with
  | zero =>
    let e : Mesh a :=
      ⟨1,{0},{0},1,by decide,by decide,s.a0,by simp,subset_refl _,
       fun n => (card_filter_le _ _).trans (by simp),fun _ h h' => (h' h).elim⟩
    exact ⟨e,by simp [e]⟩
  | succ d ih =>
    obtain ⟨r,h₁,h₂,h₃,h₄⟩ := ih
    refine ⟨r.tensor s,?_⟩
    simp only [tensor,rect_card r.size,rect_card (r.bad.trans r.size)]
    simp [h₁,h₂,h₃,h₄,pow_succ]

lemma wide_mono {T : Finset ℕ} (ht : T ⊆ s.S) (n) : wide s.L T n ⊆ wide s.L s.S n := by
  intro i hi
  obtain ⟨hi,j,hj,h⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨ht hi,j,ht hj,h⟩

end Mesh

end Erdos749.Moment.Prism
