import Erdos749.FaultSignature

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {P X Y : Finset ℕ} {a₀ a₁ : ℕ} {f g : ℕ → ℕ}

/-- A repeated certificate at two different offsets doubles the count,
using all ordered cross pairs at one new, exactly specified target. -/
theorem crossing {σ : Sig Y b} (hx : Holds P g x σ) (hy : Holds P g y σ)
    (hne : g x ≠ g y) : 2*b ≤ height P := by
  obtain ⟨hi,⟨t,ht⟩,hp⟩ := hx
  let a : Bool → ℕ := fun c => if c then x else y
  have ha (c : Bool) (i : Fin b) :
      g (a c)+(σ i).1.val ∈ row P g (a c) ∧ g (a c)+(σ i).2.val ∈ row P g (a c) :=
    by cases c; exact hy.2.2 i; exact hp i
  have hd : Function.Injective (fun c => g (a c)) := by
    intro c e he
    cases c <;> cases e <;> simp [a,hne,Ne.symm hne] at he ⊢
  let u : Bool × Fin b → Pair := fun r =>
    (g (a r.1)+(σ r.2).1.val,g (a (!r.1))+(σ r.2).2.val)
  have hc : (univ : Finset (Bool × Fin b)).card ≤
      (solutions P P (g x+g y+t)).card := by
    apply card_le_card_of_injOn u
    · rintro ⟨c,i⟩ _
      refine mem_solutions.mpr ⟨⟨row_sub _ _ _ (ha c i).1,
        row_sub _ _ _ (ha (!c) i).2⟩,?_⟩
      have hh := ht i
      cases c <;> simp only [u,a,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,ite_true,ite_false] <;> omega
    rintro ⟨c,i⟩ _ ⟨e,j⟩ _ he
    have hh := congrArg (fun z : Pair => g z.1) he
    dsimp only [u] at hh
    rw [(row_mem.mp (ha c i).1).2,(row_mem.mp (ha e j).1).2] at hh
    have hce : c = e := hd hh
    subst e
    dsimp only [u] at he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have hij := hi (show σ i = σ j from Prod.ext
      (Subtype.ext (Nat.add_left_cancel h₁)) (Subtype.ext (Nat.add_left_cancel h₂)))
    rw [hij]
  rw [card_univ,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at hc
  exact hc.trans (le_height P _)

/-- Within a parent, if the cap does not drop a full dyadic grade
then a translated child's witness, together with a single residue,
identifies the original point. No distributional hypothesis. -/
theorem dictionary (hy : Palette P g Y) (hx : X ⊆ P)
    (h : height P < 2*b) (hs : ∀ x ∈ X, b ≤ height (row P g x)) :
    X.card ≤ Y.card^(2*b+1) := by
  have hh (x : ↥X) := signature hy (hs x.val x.property)
  choose φ hφ using hh
  let code : ↥X → Sig Y b × ↥Y := fun x =>
    (φ x,⟨x.val-g x.val,(hy _ (hx x.property)).2⟩)
  have hc : Function.Injective code := by
    intro x y he
    have he' : φ x = φ y := congrArg Prod.fst he
    have h₀ : g x.val = g y.val := by
      by_contra hn
      have hp := hφ x
      rw [he'] at hp
      exact h.not_ge (crossing hp (hφ y) hn)
    have h₁ : x.val-g x.val = y.val-g y.val :=
      congrArg (fun q : Sig Y b × ↥Y => q.2.val) he
    have := (hy _ (hx x.property)).1
    have := (hy _ (hx y.property)).1
    apply Subtype.ext
    omega
  have hd := Fintype.card_le_of_injective code hc
  rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_pi_const,Fintype.card_prod,
    Fintype.card_coe] at hd
  rwa [pow_succ,pow_mul,sq]

end Erdos749.Fault
