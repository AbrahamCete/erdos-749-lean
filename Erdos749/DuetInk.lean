import Erdos749.DuetRead

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Duet

/-! A single supply of independent bits, indexed by shell, column
and projected label. A fibre can be charged for as many columns as
are injective on its links, whether they come from the long or the
short endpoint. -/

namespace Ink

variable {K Y : Type} {q g : ℕ} [DecidableEq K]

abbrev Deck (V : Finset K) := ↥V → Bool

def bit {V : Finset K} (σ : Deck V) (x : K) :=
  if h : x ∈ V then σ ⟨x,h⟩ else false

def line {V : Finset K} (σ : Deck V) (key : Y → Fin q → K) (y : Y) :=
  fun i => bit σ (key y i)

open Erdos749.Tagged.Scheme (pins)

lemma fixed (V : Finset K) (S : Finset Y) (key : Y → Fin q → K)
    (hk : ∀ y ∈ S, ∀ j, key y j ∈ V)
    (hi : ∀ y ∈ S, ∀ z ∈ S, ∀ j l, key y j = key z l → y = z ∧ j = l)
    (n : ℕ) (c : Fin q → Bool) :
    (univ.filter (fun σ : Deck V => n ≤ (S.filter fun y => line σ key y = c).card)).card *
        2^(q*n) ≤ S.card^n * Fintype.card (Deck V) := by
  let F := Fin n → ↥S
  let grp (f : F) := (univ : Finset (Deck V)).filter fun σ =>
    Function.Injective f ∧ ∀ j, line σ key (f j).val = c
  have hc : ∀ f : F, (grp f).card * 2^(q*n) ≤ Fintype.card (Deck V) := by
    intro f
    rcases (grp f).eq_empty_or_nonempty with h|⟨σ,hσ⟩
    · simp [h]
    have hs := (mem_filter.mp hσ).2
    let pos (i : Fin q × Fin n) : ↥V := ⟨key (f i.2) i.1, hk _ (f i.2).property _⟩
    have hx : Function.Injective pos := by
      intro i j he
      obtain ⟨h₁,h₂⟩ := hi _ (f i.2).property _ (f j.2).property i.1 j.1
        (congrArg Subtype.val he)
      exact Prod.ext h₂ (hs.1 (Subtype.ext h₁))
    have hit (τ) (hτ : τ ∈ grp f) (j : Fin q × Fin n) : τ (pos j) = c j.1 := by
      have hh := congrFun ((mem_filter.mp hτ).2.2 j.2) j.1
      simpa only [line,bit,dite_eq_left (hk _ (f j.2).property j.1)] using hh
    have h := pins (grp f) hx (fun τ hτ ρ hρ j => (hit τ hτ j).trans (hit ρ hρ j).symm)
    simpa only [Fintype.card_bool,Fintype.card_prod,Fintype.card_fin] using h
  have hs : (univ.filter fun σ : Deck V => n ≤ (S.filter fun y => line σ key y = c).card)
      ⊆ univ.biUnion grp := by
    intro σ hσ
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card (Fin n) ≤ Fintype.card ↥(S.filter fun y => line σ key y = c) by
        simpa only [Fintype.card_fin,Fintype.card_coe] using (mem_filter.mp hσ).2)
    let e : F := fun i => ⟨f i, (mem_filter.mp (f i).property).1⟩
    refine mem_biUnion.mpr ⟨e,mem_univ _,mem_filter.mpr ⟨mem_univ _,?_,
      fun i => (mem_filter.mp (f i).property).2⟩⟩
    intro i j he
    exact f.injective (Subtype.ext (congrArg (fun x : ↥S => x.val) he))
  apply (Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)).trans
  rw [Finset.sum_mul]
  apply le_trans (sum_le_sum (s := (univ : Finset F)) (fun f _ => hc f))
  simp [F]

def stack {V : Finset K} (S : Finset Y) (key : Y → Fin q → K) (σ : Deck V) (x : Y) :=
  S.filter fun y => line σ key y = line σ key x

def suspect (V : Finset K) (S : Finset Y) (key : Y → Fin q → K) (x : Y) (g : ℕ) :=
  univ.filter (fun σ : Deck V => g+1 ≤ (stack S key σ x).card)

theorem budget (V : Finset K) (S : Finset Y) (key : Y → Fin q → K)
    (hk : ∀ y ∈ S, ∀ j, key y j ∈ V)
    (hi : ∀ y ∈ S, ∀ z ∈ S, ∀ j l, key y j = key z l → y = z ∧ j = l)
    (x : Y) (g : ℕ) :
    (suspect V S key x g).card * 2^(q*g) ≤ S.card^(g+1) * Fintype.card (Deck V) := by
  unfold suspect stack
  let f (c : Fin q → Bool) := univ.filter (fun σ : Deck V =>
    g+1 ≤ (S.filter fun y => line σ key y = c).card)
  have hc : (univ.filter (fun σ : Deck V =>
      g+1 ≤ (S.filter fun y => line σ key y = line σ key x).card)) ⊆ univ.biUnion f :=
    fun σ hσ => mem_biUnion.mpr ⟨line σ key x,mem_univ _,by simpa [f] using hσ⟩
  have hh := sum_le_sum (s := univ) (fun c _ => fixed V S key hk hi (g+1) c)
  rw [← Finset.sum_mul,sum_const,smul_eq_mul,card_univ,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,mul_add,mul_one,pow_add,
    ← mul_assoc, mul_comm (2^q)] at hh
  apply (Nat.mul_le_mul_right _ ((card_le_card hc).trans card_biUnion_le)).trans
  exact le_of_mul_le_mul_right hh (show 0 < 2^q by positivity)

def population (V : Finset K) := Fintype.card (Deck V)

theorem price (V : Finset K) (S : Finset Y) (key : Y → Fin q → K)
    (hk : ∀ y ∈ S, ∀ j, key y j ∈ V)
    (hi : ∀ y ∈ S, ∀ z ∈ S, ∀ j l, key y j = key z l → y = z ∧ j = l)
    (x : Y) (g r : ℕ) (h : S.card ≤ 2^r) :
    (suspect V S key x g).card * 2^(q*g) ≤ 2^(r*(g+1)) * population V := by
  rw [pow_mul _ r]
  exact (budget V S key hk hi x g).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _))

end Ink

end Erdos749.Duet
