import Erdos749.JettySavings

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}
variable {L Q C : ℕ} {u v : Bool} {P : Shell n k} {R : Shell l j}
variable {U V : Word n} {Y : Finset ℕ}

variable {K : ℕ → ℕ}
variable {F : Fleet K} {z : Word n}

variable {b₀ B : ℝ}

variable {A : ℕ → ℕ}

def feeTotal (C L : ℕ) (b₀ : ℝ) := 32*C + farFee L b₀ + 200002*levy b₀ L

lemma fee_pos (hC : 0 < C) (hb : 0 < b₀) (L : ℕ) : 0 < feeTotal C L b₀ := by
  unfold feeTotal farFee levy priceFactor
  positivity

theorem service {F : Fleet (lots A)}
    (hs : Stock Q C b₀ B) (h : Active A n L B)
    (hF : earlier L F n)
    (hp : Result F (F n) (A n) Q C L b₀)
    (hc : Clear F n (32*b₀)) (z : Word n) :
    (Harbor.price (state F) n z:ℝ) ≤ feeTotal C L b₀ * tempo (lane n).width := by
  have hh := far_price h.ready hF hs.bpos (h.scale hs.Bpos) hp.licence.regular hc z
  have he := (Nat.cast_le (α:=ℝ)).mpr (mixed_cost F (F n) z)
  rw [Nat.cast_add] at he
  rw [Harbor.price,Nat.cast_add,feeTotal]
  change (mixed ((F n).store (fabric n)) ((F n).store (fabric n)) z:ℝ) +
    (mixed ((F n).store (fabric n)) (history (state F) n) z:ℝ) ≤ _
  linarith only [hp.self z,he,hh,hp.close z]

theorem journey (hs : Stock Q C b₀ B) (hb : 1 ≤ b₀)
    (ha : ∀ᶠ n in atTop, 0 < A n ∧ A n ≤ purse n) :
    ∃ S : State, (∀ n, (S n).card ≤ 4*A n*2^n) ∧
      (∀ᶠ n in atTop, (lost (S n):ℝ) ≤ localMiss Q (8*C) (A n) * 4^n) ∧
      Pace (pile S) refined := by
  obtain ⟨L,hL⟩ := fee b₀ B
  obtain ⟨F,hF,hc⟩ := launch A hs hb hL
  have live : ∀ᶠ n in atTop, Active A n L B ∧ Result F (F n) (A n) Q C L b₀ := by
    filter_upwards [ready L B,ha] with n hn hm
    have hl : Active A n L B := ⟨hn,hm.1,hm.2⟩
    exact ⟨hl,by simpa only [policy,ite_eq_left hl] using hF n⟩
  refine ⟨state F,?_,live.mono (fun _ hn => hn.2.coverage),?_⟩
  · intro n
    have hn := hF n
    unfold policy at hn
    split at hn
    · exact hn.size
    · simp [state,hn,quiet_store]
  have hf := fee_pos hs.cpos hs.bpos L
  apply charge_refined (K:=feeTotal C L b₀ * 2^73) (by positivity)
  filter_upwards [live,eventually_ge_atTop 2] with n hn ht
  intro z
  rw [mul_assoc]
  exact (service hs hn.1 (fun i _ => enclosed (hF i)) hn.2 (hc n ht) z).trans
    (mul_le_mul_of_nonneg_left hn.1.ready.improve hf.le)

end Erdos749.Jetty
