import Erdos749.InletTack

/-! The projected high intervals and low-residue tests for a target. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable [Fact P.Prime] [NeZero K] {a : ZMod P × ZMod P}

variable {r s : ZMod P}

variable {F : ℕ → Finset (ZMod P)}
open Erdos749.Trellis

def fleet (X : Finset ℕ) (K : ℕ) (a : ZMod P × ZMod P)
    (F : ℕ → Finset (ZMod P)) :=
  X.biUnion fun x => (F x).image (raw K a x)

omit [NeZero K] in
lemma aboard :
    u ∈ fleet X K a F ↔ ∃ x ∈ X, ∃ r ∈ F x, raw K a x r=u := by simp [fleet]

def gathered (Y : Finset ℕ) (K : ℕ) (a : ZMod P × ZMod P) (t i x : ℕ) :=
  trayLow Y a (request K a t x i)

def board (X : Finset ℕ) (P K t : ℕ) := X ∩ options P K t

def rate (X Y : Finset ℕ) (K : ℕ) (a : ZMod P × ZMod P)
    (F : ℕ → Finset (ZMod P)) (t i : ℕ) :=
  ∑ x ∈ board X P K t, mixed (gathered Y K a t i x) (F x) t

def token (Y : Finset ℕ) (K : ℕ) (a : ZMod P × ZMod P)
    (F : ℕ → Finset (ZMod P)) (t i x u : ℕ) :=
  ∃ r ∈ F x, raw K a x r = u ∧ ∃ y ∈ Y, u+y=t ∧ hash K a y=request K a t x i

omit [NeZero K] in
lemma per_token (Y : Finset ℕ) (K : ℕ) (a : ZMod P × ZMod P)
    (F : ℕ → Finset (ZMod P)) (t i x : ℕ) :
    Costs (token Y K a F t i x) (mixed (gathered Y K a t i x) (F x) t) := by
  apply Costs.project _ (fun s => raw K a x ((t:ZMod P)-s))
  rintro u ⟨r,hr,rfl,y,hy,hu,hv⟩
  have he : (t:ZMod P)-y=r := by rw [← hu,Nat.cast_add,raw_low,add_sub_cancel_right]
  refine ⟨(y:ZMod P),mem_meet.mpr ⟨?_,by rwa [he]⟩,by rw [he]⟩
  exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,hv⟩,rfl⟩

lemma rebate (hy : ∀ y ∈ Y, y < P*K) (a : ZMod P × ZMod P)
    (F : ℕ → Finset (ZMod P)) (t : ℕ) (h : ∀ i < 3, rate X Y K a F t i ≤ n) :
    Costs (PairAt (fleet X K a F) Y t) (3*n) := by
  let G (i u : ℕ) := ∃ x ∈ board X P K t, token Y K a F t i x u
  rw [← card_range 3]
  refine Costs.uniform _ G ?_ ?_
  · rintro u ⟨hu,y,hy',ht⟩
    obtain ⟨x,hx,r,hr,rfl⟩ := aboard.mp hu
    obtain ⟨i,hi,hg⟩ := scan (K:=K) ht
    exact ⟨i,mem_range.mpr hi,x,mem_inter.mpr ⟨hx,in_options (hy y hy') ht⟩,
      r,hr,rfl,y,hy',ht,hg⟩
  intro i hi
  refine Costs.weaken ?_ (h i (mem_range.mp hi))
  exact Costs.sum _ (token Y K a F t i) _ (fun _ hx => hx) (fun x _ => per_token Y K a F t i x)

end Erdos749.Inlet
