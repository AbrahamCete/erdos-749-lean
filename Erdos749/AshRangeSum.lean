import Erdos749.AshScatter

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Ash
open Cedar Juniper

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-!
Use as test the indicator of the attainable outputs. Some fixed
coefficient vector reaches more than half of the CRT group; taking
two sums with that same vector reaches the entire group.
-/

variable {S : Finset ℕ} [NeZero M]

def outputs (M : ℕ) [NeZero M] (a : Access k L) (S : Finset ℕ) :=
  univ.filter (fun z : ZMod M =>
    ∃ v : Fin k → ℕ, (∀ i, v i ∈ S) ∧ (word a v : ZMod M) = z)

lemma cover [NeZero L] {δ : ℝ} (hd : δ ≤ 1/4) (hm : Mix k L M S δ) :
    ∃ a : Access k L, M < 2*(outputs M a S).card := by
  let f (a : Access k L) (z : ZMod M) := if z ∈ outputs M a S then (1:ℝ) else 0
  obtain ⟨v,hv,he⟩ := hm f (fun a z => by unfold f;split <;> norm_num)
  have hl (a : Access k L) : f a (word a v) = 1 :=
    ite_eq_left_iff.mpr (fun hn => False.elim
      (hn (mem_filter.mpr ⟨mem_univ _,v,hv,rfl⟩)))
  simp only [hl,expect_const univ_nonempty] at he
  by_contra! hh
  have ht (a : Access k L) : (𝔼 z, f a z) ≤ 1/2 := by
    have hu : (2:ℝ)*(outputs M a S).card ≤ M := by exact_mod_cast hh a
    have hp : (0:ℝ) < M := Nat.cast_pos.mpr (NeZero.pos _)
    simp only [f,expect_eq_sum_div_card,card_univ,ZMod.card,← sum_filter,
      filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,mul_one]
    rw [div_le_iff₀ hp]
    linarith
  linarith only [he,hd,expect_le univ_nonempty (fun a _ => ht a)]

lemma two_sets (A : Finset (ZMod M)) (h : M < 2*A.card) (z : ZMod M) :
    ∃ x ∈ A, ∃ y ∈ A, x+y = z := by
  let U := A.image (fun x => z-x)
  have hn : ¬ Disjoint A U := by
    intro hd
    have hh := card_le_univ (A ∪ U)
    have hu : U.card = A.card := card_image_of_injective _ fun _ _ he => sub_right_inj.mp he
    rw [card_union_of_disjoint hd,ZMod.card,hu] at hh
    omega
  obtain ⟨x,hx,hx'⟩ := not_disjoint_iff.mp hn
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx'
  exact ⟨_,hx,_,hy,sub_add_cancel ..⟩

theorem reach [NeZero L] {δ : ℝ} (hd : δ ≤ 1/4) (hm : Mix k L M S δ) :
    ∃ a : Access k L, ∀ b : ℕ, ∃ v w : Fin k → ℕ,
      (∀ i, v i ∈ S) ∧ (∀ i, w i ∈ S) ∧ word a v + word a w ≡ b [MOD M] := by
  obtain ⟨a,ha⟩ := cover hd hm
  refine ⟨a,fun b => ?_⟩
  obtain ⟨x,hx,y,hy,he⟩ := two_sets _ ha (b : ZMod M)
  obtain ⟨v,hv,rfl⟩ := (mem_filter.mp hx).2
  obtain ⟨w,hw,rfl⟩ := (mem_filter.mp hy).2
  exact ⟨v,w,hv,hw,(ZMod.natCast_eq_natCast_iff ..).mp (by rw [Nat.cast_add];exact he)⟩

end Erdos749.Ash
