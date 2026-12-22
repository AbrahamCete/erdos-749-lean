import Erdos749.InletCargo

/-! A constant number of copies removes all bounded carry ambiguity.
The pricing lemmas work on truncated ranges of targets. -/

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

omit [Fact P.Prime] [NeZero K] in
lemma charge_left (h : ∀ t < w, Costs (PairAt X Y t) n) (ht : t < w) (K P : ℕ) :
    Costs (PairAt (spread X K P) Y t) (6*n) := by
  let G (i u : ℕ) := P*i ≤ u ∧ PairAt X Y (t-P*i) (u-P*i)
  refine (Costs.uniform (pins K) G ?_ ?_).weaken (Nat.mul_le_mul_right _ (pins_card _))
  · rintro u ⟨hu,v,hv,he⟩
    obtain ⟨i,hi,x,hx,rfl⟩ := spread_iff.mp hu
    exact ⟨i,hi,by omega,by simpa only [add_tsub_cancel_right] using hx,
      v,hv,by omega⟩
  intro i _
  exact (h (t-P*i) (by omega)).pull (fun u => u-P*i)
    (fun _ hx => hx.2) (fun _ _ hx hy he => by unfold G at hx hy; omega)

omit [Fact P.Prime] [NeZero K] in
lemma charge_both (h : ∀ t, Costs (PairAt X X t) n) (t K P : ℕ) :
    Costs (PairAt (spread X K P) (spread X K P) t) (6*(6*n)) :=
  charge_left (w:=t+1) (fun _ hu => (charge_left (fun v _ => h v) hu K P).flip)
    (Nat.lt_succ_self _) _ _

omit [NeZero K] in
lemma intrinsic (hF : ∀ x y, Bound (F x) (F y) c)
    (hX : ∀ t, sumRep (↑X) t ≤ n) (K : ℕ) (a : ZMod P × ZMod P) (t : ℕ) :
    Costs (PairAt (load X K a F) (load X K a F) t) (6*(6*(6*(n*c)))) :=
  charge_both (raw_cap hF hX K a) t K P

lemma inherited (hy : ∀ y ∈ Y, y < P*K)
    (h : ∀ t < w, ∀ i < 3, rate X Y K a F t i ≤ n)
    (ht : t < w) : Costs (PairAt (load X K a F) Y t) (6*(3*n)) :=
  charge_left (fun t ht => rebate hy a F t (h t ht)) ht K P

def origin (K : ℕ) (a : ZMod P × ZMod P) (t : ℕ) :=
  t/P-(3*K+head K a t+1)

lemma origin_eq (a : ZMod P × ZMod P) (h : 5*K ≤ t/P) :
    t/P = origin K a t + 3*K + head K a t + 1 := by
  have hh : head K a t < K := bin_lt _ _
  unfold origin
  omega

lemma lift_to (a : ZMod P × ZMod P) (h : 5*K ≤ t/P) (he : x+y=origin K a t)
    (hr : r+s=(t:ZMod P)) :
    ∃ i ∈ pins K, raw K a x r+P*i + raw K a y s=t := by
  obtain ⟨i,hi,hh⟩ := carry K a hr x y
  refine ⟨i,hi,?_⟩
  rw [he,← origin_eq a h] at hh
  have hl : (raw K a x r + raw K a y s)%P=t%P :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by rw [Nat.cast_add,raw_low,raw_low]; exact hr)
  calc
    _ = (raw K a x r + raw K a y s) + P*i := by ring
    _ = t%P + P*(t/P) := by rw [← hl,← hh,mul_add,← add_assoc,Nat.mod_add_div]
    _ = t := Nat.mod_add_div ..


lemma delivered (hF : ∀ x y, Page.Covers (F x) (F y))
    (h : 5*K ≤ t/P) (ho : origin K a t ∈ (↑X : Set ℕ) + ↑X) :
    t ∈ (↑(load X K a F) : Set ℕ) + ↑(load X K a F) := by
  obtain ⟨x,hx,y,hy,he⟩ := Set.mem_add.mp ho
  obtain ⟨r,hr,s,hs,hh⟩ := hF x y t
  obtain ⟨i,hi,hu⟩ := lift_to a h he hh
  have hx' : raw K a x r ∈ fleet X K a F := aboard.mpr ⟨_,hx,_,hr,rfl⟩
  have hy' : raw K a y s ∈ fleet X K a F := aboard.mpr ⟨_,hy,_,hs,rfl⟩
  exact Set.mem_add.mpr ⟨_,spread_iff.mpr ⟨i,hi,_,hx',rfl⟩,_,
    spread_iff.mpr ⟨0,by simpa using mem_pins (K:=K) (i:=0) (j:=0) (by decide) (by decide),_,hy',by simp⟩,hu⟩

end Erdos749.Inlet
