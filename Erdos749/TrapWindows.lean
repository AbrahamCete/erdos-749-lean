import Erdos749.TrapSpecial

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

def window (B : Set ℕ) (u N : ℕ) := (Ico u (u+N)).filter (· ∈ B)

@[simp] lemma mem_window : a ∈ window B u N ↔ u ≤ a ∧ a < u+N ∧ a ∈ B := by
  simp [window,and_assoc]

lemma window_zero (B : Set ℕ) (N : ℕ) : window B 0 N = box B N := by
  ext
  simp [mem_window,mem_box]

lemma window_sub (B : Set ℕ) (u N : ℕ) : window B u N ⊆ Ico u (u+N) :=
  filter_subset _ _

lemma upper (h : complete reserved D) (hc : compatible D B (k+1)) (u s : ℕ) :
    (window B u (2^s)).card ≤ (1+5*s)^k := by
  have hh := h.avoids hc (F := window B u (2^s)) (fun _ hx => (mem_window.mp hx).2.2)
  have ht := local_bound special_budget (by decide : 0 < 1) (open_bands s) hh
    (a := u) (by simpa using window_sub B u (2^s))
  rw [one_mul] at ht
  exact ht.trans (Nat.pow_le_pow_left (allowance_bound s) k)

/-- One set, cap four, all mixed caps and all companion sets at once. -/
theorem obstruction :
    ∃ D : Set ℕ, (∀ n, sumRep D n ≤ 4) ∧ oriented reserved D ∧ complete reserved D ∧
      ∀ (k : ℕ) (B : Set ℕ), compatible D B (k+1) →
        ∀ u s : ℕ, (window B u (2^s)).card ≤ (1+5*s)^k := by
  obtain ⟨D,h₁,h₂,h₃⟩ := host reserved_room
  exact ⟨D,h₁,h₂,h₃,fun _ _ h => upper h₃ h⟩

end Erdos749.Trap
