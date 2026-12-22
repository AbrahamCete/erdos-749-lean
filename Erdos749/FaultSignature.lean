import Erdos749.FaultRank

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {P X Y : Finset ℕ} {a₀ a₁ : ℕ} {f g : ℕ → ℕ}

/-- A fibre is identified by its nonnegative offset. It need not contain
every allowed remainder, and the translates need not be disjoint outside
their actual assigned points. -/
def Palette (P : Finset ℕ) (g : ℕ → ℕ) (Y : Finset ℕ) :=
  ∀ x ∈ P, g x ≤ x ∧ x-g x ∈ Y

lemma Palette.subset (hy : Palette P g Y) (h : X ⊆ P) : Palette X g Y :=
  fun x hx => hy x (h hx)

lemma Palette.row_size (hy : Palette P g Y) (x : ℕ) : (row P g x).card ≤ Y.card := by
  apply card_le_card_of_injOn (fun a => a-g a)
  · exact fun a ha => (hy _ (row_mem.mp ha).1).2
  intro a ha b hb he
  obtain ⟨ha,h₁⟩ := row_mem.mp ha
  obtain ⟨hb,h₂⟩ := row_mem.mp hb
  have := (hy _ ha).1
  have := (hy _ hb).1
  dsimp only at he
  omega

abbrev Sig (Y : Finset ℕ) (b : ℕ) := Fin b → (↥Y × ↥Y)

def Holds (P : Finset ℕ) (g : ℕ → ℕ) (x : ℕ) (σ : Sig Y b) :=
  Function.Injective σ ∧
  (∃ t, ∀ i, (σ i).1.val+(σ i).2.val = t) ∧
  ∀ i, g x+(σ i).1.val ∈ row P g x ∧ g x+(σ i).2.val ∈ row P g x

lemma signature (hy : Palette P g Y) (hc : b ≤ height (row P g x)) :
    ∃ σ : Sig Y b, Holds P g x σ := by
  obtain ⟨t,⟨φ⟩⟩ := height_witness hc
  have hp (i : Fin b) := (mem_solutions.mp (φ i).property).1
  have hh {a : ℕ} (h : a ∈ row P g x) : g x ≤ a ∧ a-g x ∈ Y := by
    obtain ⟨ha,he⟩ := row_mem.mp h
    rw [← he]; exact hy a ha
  let σ : Sig Y b := fun i =>
    (⟨(φ i).val.1-g x,(hh (hp i).1).2⟩,⟨(φ i).val.2-g x,(hh (hp i).2).2⟩)
  have he (i : Fin b) : (g x+(σ i).1.val,g x+(σ i).2.val) = (φ i).val := by
    dsimp only [σ]
    rw [Nat.add_sub_of_le (hh (hp i).1).1,Nat.add_sub_of_le (hh (hp i).2).1]
  refine ⟨σ,?_,⟨t-2*g x,?_⟩,?_⟩
  · intro i j hij
    apply φ.injective
    apply Subtype.ext
    rw [← he i,← he j,hij]
  · intro i
    have hu := (mem_solutions.mp (φ i).property).2
    rw [← he] at hu
    dsimp only at hu
    omega
  intro i
  have hu := hp i
  rw [← he] at hu
  exact hu

end Erdos749.Fault
