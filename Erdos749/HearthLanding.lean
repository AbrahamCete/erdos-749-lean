import Erdos749.HearthStep

open Finset Filter Real AdditiveCombinatorics Erdos749.Packets
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Hearth

variable {a b d i j k l m n N M P D L T K C U B z t x y u H : ℕ} {A S R : Set ℕ}
  {F G X W V : Finset ℕ}
variable {V₀ : ℕ → Finset ℕ}

def edge (d n : ℕ) := (4^d*2)^n

lemma edge_pos (d n : ℕ) : 1 ≤ edge d n := by unfold edge; exact Nat.succ_le_of_lt (by positivity)

lemma edge_succ (d n : ℕ) : edge d (n+1) = (4^d*2)*edge d n := by
  unfold edge; rw [pow_succ']

lemma edge_above (d n : ℕ) : n < edge d n :=
  Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left 2 (show 0 < 4^d by positivity)) n)

lemma stairs (J : ℕ → Finset ℕ → Prop) (h : J 0 F)
    (hs : ∀ i G, J i G → ∃ G', G ⊆ G' ∧ J (i+1) G') :
    ∃ B : ℕ → Finset ℕ, B 0 = F ∧ Monotone B ∧ ∀ i, J i (B i) := by
  let T (i : ℕ) := {G : Finset ℕ // J i G}
  have hh (i : ℕ) (G : T i) : ∃ G' : T (i+1), G.val ⊆ G'.val := by
    obtain ⟨G',he,hj⟩ := hs i G.val G.property
    exact ⟨⟨G',hj⟩,he⟩
  let B : (i : ℕ) → T i := Nat.rec (motive:=T) ⟨F,h⟩ fun i G => (hh i G).choose
  exact ⟨fun i => (B i).val,rfl,monotone_nat_of_le_succ (fun i =>
    (hh i (B i)).choose_spec),fun i => (B i).property⟩

lemma union_cap {B : ℕ → Finset ℕ} (hm : Monotone B)
    (hc : ∀ i u, H ≤ u → ways (B i) (B i) u ≤ C) (u : ℕ) (hu : H ≤ u) :
    sumRep (⋃ i, (B i : Set ℕ)) u ≤ C := by
  let A := ⋃ i, (B i : Set ℕ)
  have he : ∀ᶠ i in atTop, ∀ x ∈ box A (u+1), x ∈ B i := by
    apply (eventually_all_finset _).mpr
    intro x hx
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp (mem_box.mp hx).2
    exact (eventually_ge_atTop j).mono (fun i hi => hm hi hj)
  obtain ⟨i,hi⟩ := he.exists
  have hh : box A (u+1) ⊆ B i := fun _ h => hi _ h
  rw [← (FiniteTest.clipped A (Nat.lt_succ_self u)).1]
  exact (ways_mono hh hh u).trans (hc i u hu)

theorem Stage.land (hd : 1 ≤ d) (h : Stage F S V₀ H (edge d n) (2^n) d)
    (hr : ∀ m ≥ n, Ready S V₀ (edge d m) (edge d (m+1)) (2^(m+1)) d) :
    ∃ A : Set ℕ, (↑F : Set ℕ) ⊆ A ∧ (∀ t ∈ S, Holds A V₀ t) ∧
      ∀ u ≥ H, sumRep A u ≤ 2*d := by
  let J (i : ℕ) (G : Finset ℕ) := Stage G S V₀ H (edge d (n+i)) (2^(n+i)) d
  have hs (i : ℕ) (G : Finset ℕ) (hg : J i G) : ∃ G', G ⊆ G' ∧ J (i+1) G' := by
    have hh := hr (n+i) (by omega)
    rw [pow_succ'] at hh
    unfold J at *
    rw [← add_assoc, pow_succ']
    exact hg.step hd (by exact Nat.succ_le_of_lt (by positivity))
      (edge_succ ..) hh
  obtain ⟨B,h₀,hm,hB⟩ := stairs J h hs
  refine ⟨⋃ i, (B i : Set ℕ),?_,?_,union_cap hm ?_⟩
  · rw [← h₀]; exact Set.subset_iUnion (fun i => (B i : Set ℕ)) 0
  · intro t ht
    have he : t < edge d (n+t) := (show t ≤ n+t by omega).trans_lt (edge_above ..)
    exact ((hB t).work t (mem_box.mpr ⟨he,ht⟩)).mono
      (Set.subset_iUnion (fun i => (B i : Set ℕ)) t)
  · intro i u hu
    have hg := hB i
    have he := hg.safe u hu
    unfold score load at he
    omega

end Erdos749.Hearth
