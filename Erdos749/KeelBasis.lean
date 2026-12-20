import Erdos749.KeelBroker

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Keel
open Trellis Harbor Splice Timber Page

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


open Jetty (Ready Near indices index_mem pivot pivot_good crossing gate rung stop hops firstTilt
  laterTilt priceFactor chance charge toll levy)

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ : Mark n} {jₗ : Mark l} {Y : Finset ℕ}
open Jetty (sum_val unique_residue lift_fibre)
variable {B b₀ : ℝ} {z : Word n}

open scoped Pointwise
open Trident (Flexible)
open Jetty (farFee ready)

def feeTotal (C L : ℕ) (b₀ : ℝ) := 32*C + farFee L b₀ + factor*levy b₀ L

lemma fee_pos (hC : 0 < C) (hb : 0 < b₀) (L : ℕ) : 0 < feeTotal C L b₀ := by
  unfold feeTotal farFee levy priceFactor factor
  positivity

theorem service (hs : Flexible C b₀ B) (h : Ready n L B)
    (hF : earlier L F n)
    (hp : Result F (F n) C L b₀)
    (hc : Clear F n (32*b₀)) (z : Word n) :
    (Harbor.price (state F) n z:ℝ) ≤ feeTotal C L b₀ * tempo (lane n).width := by
  have hh := far_price h hF hs.bpos (scale h hs.Bpos) hp.licence.regular hc z
  have he := (Nat.cast_le (α:=ℝ)).mpr (mixed_cost F (F n) z)
  rw [Nat.cast_add] at he
  rw [Harbor.price,Nat.cast_add,feeTotal]
  change (mixed (store (F n)) (store (F n)) z:ℝ) +
    (mixed (store (F n)) (history (state F) n) z:ℝ) ≤ _
  linarith only [hp.self z,he,hh,hp.close z]

theorem journey (hs : Flexible C b₀ B) (hb : 1 ≤ b₀) :
    ∃ S : State, (∀ᶠ n in atTop, Covers (S n) (S n)) ∧ Pace (pile S) refined := by
  obtain ⟨L,hL⟩ := fee b₀ B
  obtain ⟨F,hF,hc⟩ := assemble hs hb hL
  have live : ∀ᶠ n in atTop, Ready n L B ∧ Result F (F n) C L b₀ := by
    filter_upwards [ready L B] with n hn
    exact ⟨hn,by simpa only [policy,ite_eq_left hn] using hF n⟩
  refine ⟨state F,live.mono (fun _ hn => hn.2.coverage),?_⟩
  have hf := fee_pos hs.cpos hs.bpos L
  apply charge_refined (K:=feeTotal C L b₀ * 2^73) (by positivity)
  filter_upwards [live,eventually_ge_atTop 2] with n hn ht
  intro z
  rw [mul_assoc]
  exact (service hs hn.1 (fun i _ => enclosed (hF i)) hn.2 (hc n ht) z).trans
    (mul_le_mul_of_nonneg_left hn.1.improve hf.le)

theorem supply : ∃ (C : ℕ) (b₀ B : ℝ), Flexible C b₀ B ∧ 1 ≤ b₀ := by
  obtain ⟨C,b,B,hs⟩ := Trident.flexible
  have hb := hs.bpos
  refine ⟨C,1+b,B,⟨hs.cpos,by positivity,hs.Bpos,?_⟩,by linarith⟩
  intro m a hm A ha
  obtain ⟨Ω,inst,inh,f,hh,hc,h⟩ := hs.supply m a hm A ha
  refine ⟨Ω,inst,inh,f,hh,hc,fun s hw t => ?_⟩
  exact light_larger hb (by linarith) (mul_pos hs.Bpos (demand_pos m s)).le (h s hw t)

lemma all_large {S : State} (h : ∀ᶠ n in atTop, Covers (S n) (S n)) :
    ∀ᶠ t : ℕ in atTop, t ∈ pile S + pile S := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop (4^N*3)] with t ht
  let n := Nat.log 4 (t/3)
  have he := (Nat.le_div_iff_mul_le (by decide : 0 < 3)).2 ht
  have hh : N ≤ n := Nat.le_log_of_pow_le (by decide) he
  have hp := lt_of_lt_of_le (by positivity : 0 < 4^N) he
  have hl := Nat.mul_le_of_le_div 3 _ _ (Nat.pow_log_le_self 4 hp.ne')
  have hu := (Nat.div_lt_iff_lt_mul (by decide : 0 < 3)).1
    (Nat.lt_pow_succ_log_self (by decide : 1 < 4) (t/3))
  rw [mul_comm _ 3] at hl hu
  exact lift_interval (n := n) hl hu (mixed_hit.mpr (hN n hh _))

/-- A deterministic asymptotic basis of order two with a pointwise representation
bound of order log x (log log log x)^2 / (log log x)^2. -/
theorem basis :
    ∃ A : Set ℕ, (∀ᶠ t : ℕ in atTop, t ∈ A + A) ∧ Pace A refined := by
  obtain ⟨_,_,_,hs,hb⟩ := supply
  obtain ⟨S,hc,hp⟩ := journey hs hb
  exact ⟨pile S,all_large hc,hp⟩

end Erdos749.Keel
