import Erdos749.FourthPeel

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Fourth

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-! Reflection leaves spacing and representation bounds unchanged. -/

def spaced (F : Finset ℕ) (M : ℕ) :=
  ∀ x ∈ F, ∀ y ∈ F, x < y → x+M ≤ y

structure seed (F : Finset ℕ) (N M : ℕ) : Prop where
  loc : F ⊆ range N
  gap : spaced F M
  sidon : ∀ n : ℕ, ways F F n ≤ 2

lemma seed.sub (h : seed F N M) (hu : U ⊆ F) : seed U N M :=
  ⟨hu.trans h.loc,fun _ hx _ hy => h.gap _ (hu hx) _ (hu hy),
    fun n => (ways_mono hu hu n).trans (h.sidon n)⟩

lemma seed.flip (h : seed F (N+1) M) :
    seed (reflected F N) (N+1) M ∧ (reflected F N).card = F.card := by
  have hh (x : ℕ) (hx : x ∈ F) : x ≤ N := Nat.le_of_lt_succ (mem_range.mp (h.loc hx))
  refine ⟨⟨?_,?_,?_⟩,card_image_of_injOn ?_⟩
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (by omega)
  · intro x hx y hy ht
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have := hh u hu
    have := hh v hv
    have := h.gap v hv u hu (by omega)
    omega
  · exact (Flag.reflected_bound h.sidon hh hh).finite
  · intro x hx y hy he
    have := hh x hx
    have := hh y hy
    dsimp at he
    omega

theorem choice (hc : ∀ n, sumRep D n ≤ c) (hf : seed F (N+1) M)
    (hk : F.card*c ≤ k*(k+1)) :
    ∃ B : Finset ℕ, seed B (N+1) M ∧ F.card ≤ 2*B.card ∧ compatible D B k := by
  obtain ⟨U,hu,h₁,j,h₂,h₃⟩ := peel hc hf.loc k
  have he := card_sdiff_of_subset hu
  by_cases hm : F.card ≤ 2*U.card
  · exact ⟨U,hf.sub hu,hm,h₁⟩
  obtain ⟨hb,hh⟩ := (hf.sub (Finset.sdiff_subset (s := F) (t := U))).flip
  have ht : j*c ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos k)
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right c (h₂.trans (by omega))).trans hk
  exact ⟨_,hb,by omega,fun n => (h₃ n).trans ht⟩

end Erdos749.Trap.Fourth
