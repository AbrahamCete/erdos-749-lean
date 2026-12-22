import Erdos749.InletFleet

/-! Complete prime patches can vary with the high letter. Their
mixed self charge is paid once per high representation, not once per
possible lower carry sequence. -/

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

def hauls (X : Finset ℕ) (t : ℕ) :=
  (antidiagonal t).filter fun z => z.1 ∈ X ∧ z.2 ∈ X

lemma count_hauls (X : Finset ℕ) (t : ℕ) :
    #(hauls X t) = sumRep (↑X) t := by simp [sumRep_def,hauls]

lemma haul (hx : x ∈ X) (hy : y ∈ X) (hz : x+y=t) : (x,y) ∈ hauls X t :=
  mem_filter.mpr ⟨mem_antidiagonal.mpr hz,hx,hy⟩

omit [NeZero K] in
lemma at_pair (h : Bound (F x) (F y) c) (K : ℕ) (a : ZMod P × ZMod P) (t : ℕ) :
    Costs (fun u => ∃ r ∈ F x, raw K a x r = u ∧ ∃ s ∈ F y, u+raw K a y s=t) c := by
  refine Costs.weaken (Costs.project _ (raw K a x) ?_) (h t)
  rintro u ⟨r,hr,rfl,s,hs,hh⟩
  have he : (t:ZMod P) - r = s := by rw [← hh,Nat.cast_add,raw_low,raw_low,add_sub_cancel_left]
  exact ⟨r,mem_meet.mpr ⟨hr,by rwa [he]⟩,rfl⟩

def dock (K : ℕ) (a : ZMod P × ZMod P) (t i : ℕ) :=
  t/P+i-(3*K+head K a t+1)

omit [NeZero K] in
lemma raw_cap (hF : ∀ x y, Bound (F x) (F y) c)
    (hX : ∀ t, sumRep (↑X) t ≤ n) (K : ℕ) (a : ZMod P × ZMod P) (t : ℕ) :
    Costs (PairAt (fleet X K a F) (fleet X K a F) t) (6*(n*c)) := by
  let G (z : ℕ × ℕ) (u : ℕ) :=
    ∃ r ∈ F z.1, raw K a z.1 r=u ∧ ∃ s ∈ F z.2, u+raw K a z.2 s=t
  let H (i u : ℕ) := ∃ z ∈ hauls X (dock K a t i), G z u
  refine (Costs.uniform (pins K) H ?_ ?_).weaken (Nat.mul_le_mul_right _ (pins_card _))
  · rintro u ⟨hu,v,hv,ht⟩
    obtain ⟨x,hx,r,hr,rfl⟩ := aboard.mp hu
    obtain ⟨y,hy,s,hs,rfl⟩ := aboard.mp hv
    have hl : r+s=t := by rw [← ht,Nat.cast_add,raw_low,raw_low]
    obtain ⟨i,hi,he⟩ := carry K a hl x y
    rw [ht] at he
    have hh : x+y=dock K a t i := by unfold dock; omega
    exact ⟨i,hi,(x,y),haul hx hy hh,r,hr,rfl,s,hs,ht⟩
  intro i _
  refine (Costs.uniform (hauls X (dock K a t i)) G
    (fun _ hx => hx) (fun z _ => at_pair (hF _ _) K a t)).weaken ?_
  rw [count_hauls]
  exact Nat.mul_le_mul_right _ (hX _)

def spread (Z : Finset ℕ) (K P : ℕ) :=
  (pins K).biUnion fun i => Z.image fun z => z+P*i

omit [Fact P.Prime] [NeZero K] in
lemma spread_iff : u ∈ spread X K P ↔ ∃ i ∈ pins K, ∃ x ∈ X, x+P*i=u := by simp [spread]

def load (X : Finset ℕ) (K : ℕ) (a : ZMod P × ZMod P) (F : ℕ → Finset (ZMod P)) :=
  spread (fleet X K a F) K P

omit [NeZero K] in
lemma load_ge (hu : u ∈ load X K a F) : P*K ≤ u := by
  obtain ⟨i,_,x,hx,rfl⟩ := spread_iff.mp hu
  obtain ⟨y,_,r,_,rfl⟩ := aboard.mp hx
  exact (raw_ge ..).trans (Nat.le_add_right ..)

end Erdos749.Inlet
