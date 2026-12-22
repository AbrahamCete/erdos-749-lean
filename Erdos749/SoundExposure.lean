import Erdos749.SoundDebits

/-! The estimates of the two previous files give the exponential
moment budget for a single exposed shift, conditional on the entire
past. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}

namespace Key


def tilt (V V' : Key e R) : ℝ := V.tax V' * Real.log 2

lemma tilt_nonneg (V V' : Key e R) : 0 ≤ V.tilt V' :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by norm_num))

lemma tilt_cost (V V' : Key e R) (hc : 340*c ≤ 2^e) :
    Real.exp (V.tilt V') * ↑(340*1*c) ≤ V.fare V' := by
  rw [tilt,Real.exp_nat_mul,Real.exp_log (by norm_num),fare,pow_add,mul_one]
  exact_mod_cast Nat.mul_le_mul_left (2^(V.tax V')) hc

variable [Fact R.Prime]

lemma ledger_fee (s : V.Drawn S) (s' : V'.Drawn S) (g : V.Path V')
    (hA : Ballast e R c A) (σ : ℕ → ZMod R) (t : ℕ)
    (hu : amp e ≤ u) (hu' : u ≤ V'.h) :
    tariff A (V.ledger V' A σ S u t) ≤ ↑(340*1*c) / (V.fare V':ℝ) := by
  have he : V.B.n*(V.jump V' * V'.s) = V'.C.n := by rw [← mul_assoc,g.multiply,V'.step.next]
  refine (trace_history g A σ S u t).light g.positive V'.W.positive (span_pos V'.W.pos u)
    (span_period hu') ?_ ?_ ?_ hA.cap ?_ (Nat.two_pow_pos _) (tollgate s g A σ t hu)
  · rw [g.multiply]; exact V'.step.cop
  · rw [he,ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt V'.C.pos (g.small.trans_lt (beyond hA.lower))
  · rw [he]
    exact hA.test _ _ V'.C.pos g.small (Nat.mul_pos g.positive V'.W.positive)
      ((Nat.le_mul_of_pos_left _ V.B.pos).trans (he.le.trans g.small))
  · intro p
    split
    · next hp => exact s'.small _ hu' _ (V'.B.name hp) _ (span_le ..)
    · simp

def restrictShift (V : Key e R) (σ : ℕ → ZMod R) (p : Fin V.B.n) := σ p

lemma expense (h : V'.Slot u w) (V : Key e R)
    (A : Finset (ZMod R)) (σ τ : ℕ → ZMod R) (S : WordSet (Tags e)) (t : ℕ) :
    Costs (PairAt (V'.shell A τ S u w) (V.older V' A σ S) t)
      (needed A (V.ledger V' A σ S u t) t (V'.restrictShift τ)) := by
  apply Costs.flip
  let F (p : Fin V'.B.n) := (V.ledger V' A σ S u t p).filter fun y =>
    ((t-y:ℕ) : ZMod R) - V'.restrictShift τ p ∈ A
  refine Costs.sum univ (fun p y => y ∈ F p) (fun p => #(F p)) ?_
    (fun p _ => Costs.plain _ fun _ hx => hx)
  rintro y ⟨hy,x,hx,ht⟩
  obtain ⟨v,hv,hy⟩ := mem_biUnion.mp hy
  obtain ⟨a,b,z,k,r⟩ := receipt hx
  let p : Fin V'.B.n := ⟨x%V'.B.n,Nat.mod_lt _ V'.B.pos⟩
  have hr : V'.Traceable S u t p y := by
    refine ⟨by omega,by rw [show t-y=x by omega],r.word,?_⟩
    rw [show t-y=x by omega]
    exact r.frame h
  refine ⟨p,mem_univ _,mem_filter.mpr ⟨mem_biUnion.mpr ⟨v,hv,mem_filter.mpr ⟨hy,hr⟩⟩,?_⟩⟩
  rw [show t-y=x by omega]
  exact r.aux

end Key

end Erdos749.Sound
