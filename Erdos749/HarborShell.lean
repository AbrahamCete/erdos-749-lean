import Erdos749.HarborCount

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators Pointwise
open Function
variable {n l m x y t : ℕ} {S T : Finset (Word n)}

abbrev State := ∀ n : ℕ, Finset (Word n)

def shell (S : Finset (Word n)) : Finset ℕ :=
  (Ico (4^n) (17*4^n)).filter fun x => (x : Word n) ∈ S

def pile (F : State) : Set ℕ := {x | ∃ n, x ∈ shell (F n)}

def before (F : State) (n : ℕ) := (range n).biUnion fun l => shell (F l)

def history (F : State) (n : ℕ) := (before F n).image (Nat.cast : ℕ → Word n)

@[simp] lemma mem_shell :
    x ∈ shell S ↔ (4^n ≤ x ∧ x < 17*4^n) ∧ (x : Word n) ∈ S := by
  simp [shell]

lemma mem_before {F : State} :
    x ∈ before F n ↔ ∃ l < n, x ∈ shell (F l) := by
  simp [before]

lemma mem_history {F : State} {u : Word n} :
    u ∈ history F n ↔ ∃ x ∈ before F n, (x : Word n) = u := mem_image

lemma residues {α : Type} (X : Finset α) (g : α → ℕ) (u : Word n)
    (hi : Set.InjOn g X) (h : ∀ a ∈ X, g a < m * 4^n)
    (hu : ∀ a ∈ X, (g a : Word n) = u) : X.card ≤ m := by
  apply le_trans _ (card_range m).le
  apply card_le_card_of_injOn (fun a => g a / 4^n)
  · intro a ha
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (h a ha))
  · intro a ha b hb he
    have hh := congrArg ZMod.val ((hu a ha).trans (hu b hb).symm)
    simp only [ZMod.val_natCast] at hh
    apply hi ha hb
    exact (Nat.mod_add_div (g a) (4^n)).symm.trans
      ((congrArg₂ Nat.add hh (congrArg (4^n * ·) he)).trans (Nat.mod_add_div (g b) (4^n)))

lemma by_residue {α : Type} (X : Finset α) (g : α → ℕ) (Y : Finset (Word n))
    (hi : Set.InjOn g X) (h : ∀ a ∈ X, g a < m * 4^n)
    (hu : ∀ a ∈ X, (g a : Word n) ∈ Y) : X.card ≤ Y.card * m := by
  apply count_rows X (fun a => (g a : Word n)) Y hu
  intro u _
  exact residues _ g u (hi.mono (show (↑(cell X (fun a => (g a : Word n)) u) : Set α) ⊆ X
    from fun _ ha => (mem_cell.mp ha).1))
    (fun _ ha => h _ (mem_cell.mp ha).1) (fun _ ha => (mem_cell.mp ha).2)

lemma shell_card (S : Finset (Word n)) : (shell S).card ≤ S.card * 17 :=
  by_residue (shell S) id S (fun _ _ _ _ h => h)
    (fun _ h => (mem_shell.mp h).1.2) (fun _ h => (mem_shell.mp h).2)

lemma before_card (F : State) (n : ℕ) :
    (history F n).card ≤ (∑ i ∈ range n, (F i).card) * 17 := by
  rw [sum_mul]
  exact card_image_le.trans ((card_biUnion_le ..).trans (sum_le_sum fun i _ => shell_card (F i)))

lemma member_lift (hx : x < 4^n) (hs : (x : Word n) ∈ S) (hl : 1 ≤ l) (hu : l ≤ 16) :
    l*4^n+x ∈ shell S := by
  rw [mem_shell]
  have h₁ := Nat.mul_le_mul_right (4^n) hl
  have h₂ := Nat.mul_le_mul_right (4^n) hu
  refine ⟨by omega, ?_⟩
  have he := CharP.cast_eq_zero (Word n) (4^n)
  rw [Nat.cast_add, Nat.cast_mul, he, mul_zero, zero_add]
  exact hs

end Erdos749.Harbor
