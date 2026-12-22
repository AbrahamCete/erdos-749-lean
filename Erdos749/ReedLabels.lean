import Erdos749.ReedArray

/-! Pairwise independent labels generated from only logarithmically many
ring elements. No division in the coefficient ring is required. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed
open scoped BigOperators

variable {U V : Type*}

def Evenly [Fintype U] [Fintype V] (f : U → V) : Prop :=
  ∀ c : V → ℝ, (𝔼 x, c (f x)) = 𝔼 y, c y

theorem evenly_of_turns [Fintype U] [Nonempty U] [Fintype V] [AddCommGroup V]
    {f : U → V} (h : ∀ v, ∃ e : Equiv.Perm U, ∀ u, f (e u) = f u + v) : Evenly f := by
  intro c
  calc
    _ = 𝔼 v, 𝔼 u, c (f u + v) := by
      conv_lhs => rw [← expect_const (univ_nonempty (α:=V)) (𝔼 x, c (f x))]
      refine expect_congr rfl fun v _ => ?_
      obtain ⟨e,he⟩ := h v
      exact (Fintype.expect_equiv e _ _ fun u => congrArg c (he u).symm).symm
    _ = _ := by
      rw [expect_comm]
      conv_rhs => rw [← expect_const (univ_nonempty (α:=U)) (𝔼 v, c v)]
      exact expect_congr rfl fun u _ =>
        Fintype.expect_equiv (Equiv.addLeft (f u)) _ _ fun _ => rfl

theorem pick [Fintype U] [Nonempty U] (c : U → ℝ) : ∃ x, c x ≤ 𝔼 u, c u := by
  have he : ∑ u, c u = ∑ _ : U, 𝔼 u, c u := by
    rw [sum_const,nsmul_eq_mul,expect_eq_sum_div_card,mul_div_cancel₀]
    exact_mod_cast (card_pos.mpr univ_nonempty).ne'
  obtain ⟨x,_,hx⟩ := exists_le_of_sum_le univ_nonempty he.le
  exact ⟨x,hx⟩

def tags (s : ℕ) : Finset (Label s) := univ.erase ∅

variable {s : ℕ} {a b : Label s}

@[simp] theorem mem_tags : a ∈ tags s ↔ a.Nonempty := by
  simp [tags,nonempty_iff_ne_empty]

theorem card_tags (s : ℕ) : #(tags s) = 2^s - 1 := by
  rw [tags,card_erase_of_mem (mem_univ _),card_univ]
  simp [Label]

variable [AddCommGroup V]

def tag (u : Fin s → V) (a : Label s) := ∑ i ∈ a, u i

def spike (i : Fin s) (x : V) (j : Fin s) := if i = j then x else 0

@[simp] lemma tag_add (u v : Fin s → V) (a : Label s) :
    tag (u+v) a = tag u a + tag v a := by
  simp [tag,sum_add_distrib]

@[simp] lemma tag_spike (i : Fin s) (x : V) (a : Label s) :
    tag (spike i x) a = if i ∈ a then x else 0 := by
  simp [tag,spike]

theorem dual_spike (ha : a.Nonempty) (hb : b.Nonempty) (hn : a ≠ b) (x y : V) :
    ∃ v, tag v a = x ∧ tag v b = y := by
  by_cases hs : a ⊆ b
  · obtain ⟨i,hi⟩ := ha
    obtain ⟨j,hj,hj'⟩ := not_subset.mp (show ¬b ⊆ a from fun h => hn (Subset.antisymm hs h))
    exact ⟨spike i x + spike j (y-x),by simp [hi,hj'],by simp [hs hi,hj]⟩
  · obtain ⟨i,hi,hi'⟩ := not_subset.mp hs
    obtain ⟨j,hj⟩ := hb
    by_cases hj' : j ∈ a
    · exact ⟨spike i (x-y) + spike j y,by simp [hi,hj'],by simp [hi',hj]⟩
    · exact ⟨spike i x + spike j y,by simp [hi,hj'],by simp [hi',hj]⟩

variable [Fintype V]

lemma simple (ha : a.Nonempty) : Evenly (fun u : Fin s → V => tag u a) := by
  obtain ⟨i,hi⟩ := ha
  exact evenly_of_turns fun x => ⟨Equiv.addRight (spike i x),fun u => by simp [hi]⟩

lemma joint (ha : a.Nonempty) (hb : b.Nonempty) (hn : a ≠ b) :
    Evenly (fun u : Fin s → V => (tag u a,tag u b)) := by
  refine evenly_of_turns fun ⟨x,y⟩ => ?_
  obtain ⟨v,hv,hw⟩ := dual_spike ha hb hn x y
  exact ⟨Equiv.addRight v,fun u => by ext <;> simp [hv,hw]⟩

end Erdos749.Reed
