import Erdos749.RelayPool
import Erdos749.CascadeBottom

open Finset Real AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

namespace Plan
variable (a : Plan) {p k l N : ℕ}

def layers (k l : ℕ) := a.pool (a.region k l) k l
def Thin (R : Row p) (k l : ℕ) :=
  ∀ x ∈ a.pool (a.recent k) k l, (fibre R k l (a.pool (a.recent k) k l) x).card ≤ 2^(3*k)
def Quiet (R : Row p) (k l : ℕ) :=
  (repeaters R k l (a.layers k l)).card * 2^(3*k) ≤ 2^(a.size (a.region k l) k)
def Ready (R : Row p) (k l : ℕ) :=
  l < a.time k → (a.Near k l → a.Thin R k l) ∧ (¬a.Near k l → a.Quiet R k l)

variable [Fact p.Prime]

lemma thin_risk (hp : 2^a.D ≤ p) (hN : k ≤ N) (hk : deadline p a.D ≤ k)
    (hl : a.start ≤ l) (ht : l < a.time k) :
    Risk (space p N) (2^(2*k)) (fun w => a.Thin (extend w) k l) := by
  have hd := ht.trans_le (a.early _)
  let s := a.recent k
  have hc := (a.pool_count (hl.trans hd.le) hl s).trans
    (Nat.pow_le_pow_right (by decide) (a.entropy s hd.le))
  have hm : ∀ x ∈ a.pool s k l,
      ((a.pool s k l).filter (Aligned l x)).card ≤ 2^(0+4)*p^(k-l) := by
    intro x hx
    apply (a.pool_mates hd hx).trans
    apply le_trans (Nat.pow_le_pow_right (by decide) (a.row_budget ht))
    rw [pow_mul]
    exact (Nat.pow_le_pow_left hp _).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hh := maximum hN (a.bounded hp s k l) hk hc hm
  rw [zero_add] at hh
  exact hh.shrink (Nat.pow_le_pow_right (by decide) (by omega))

lemma quiet_risk (hp : 2^a.D ≤ p) (hN : k ≤ N) (hk : a.start ≤ k)
    (hl : a.start ≤ l) (ht : l < k) (hn : ¬a.Near k l) :
    Risk (space p N) (2^(2*k)) (fun w => a.Quiet (extend w) k l) := by
  let s := a.region k l
  let f := fun w : Draw p N => (repeaters (extend w) k l (a.pool s k l)).card
  apply Risk.markov (T := 2^(a.size s k)) (f := fun w => f w * 2^(3*k))
    (by positivity) _ (fun _ _ h => h)
  have he := repeat_total hN (a.bounded hp s k l) (fun _ hx => a.pool_mates ht hx)
  apply le_of_mul_le_mul_right _ (pow_pos (Fact.out (p := p.Prime)).pos (k-l))
  rw [← Finset.sum_mul]
  calc
    _ = ((∑ w ∈ space p N, f w) * p^(k-l))*2^(5*k) := by
      rw [show 5*k = 3*k+2*k by omega,pow_add]; ring
    _ ≤ ((a.pool s k l).card*2^(a.rows k l)*(space p N).card)*2^(5*k) :=
      Nat.mul_le_mul_right _ he
    _ ≤ (2^(a.gross s k l)*2^(a.rows k l)*(space p N).card)*2^(5*k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (a.pool_count hk hl s)))
    _ = 2^(a.gross s k l+a.rows k l+5*k)*(space p N).card := by
      rw [pow_add,pow_add]; ring
    _ ≤ 2^(a.size s k+a.D*(k-l))*(space p N).card :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (a.far_cost hk ht hn))
    _ = 2^(a.size s k)*(space p N).card*(2^a.D)^(k-l) := by
      rw [pow_add,pow_mul]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)

def beginAt (a : Plan) (p : ℕ) := a.start + deadline p a.D

theorem choose_rows (hp : 2^a.D ≤ p) (N : ℕ) :
    ∃ R : Row p, ∀ k ≥ a.beginAt p, k ≤ N → ∀ l ∈ Ico (a.beginAt p) k, a.Ready R k l := by
  let F := fun k l (w : Draw p N) => a.Ready (extend w) k l
  have hh : ∀ k ≥ a.beginAt p, k ≤ N → ∀ l ∈ Ico (a.beginAt p) k,
      Risk (space p N) (2^(2*k)) (F k l) := by
    intro k hk hk' l hl
    obtain ⟨hl,ht⟩ := mem_Ico.mp hl
    unfold beginAt at hk hl
    by_cases h : l < a.time k
    · by_cases hn : a.Near k l
      · exact (a.thin_risk hp hk' (by omega) (by omega) h).mono
          fun _ _ he _ => ⟨fun _ => he,fun hh => (hh hn).elim⟩
      · exact (a.quiet_risk hp hk' (by omega) (by omega) ht hn).mono
          fun _ _ he _ => ⟨fun hh => (hn hh).elim,fun _ => he⟩
    · exact Risk.sure fun _ _ he => (h he).elim
  have h₀ : 1 ≤ a.beginAt p := by unfold beginAt deadline; omega
  obtain ⟨w,_,hw⟩ := lottery (F := F) (show (space p N).Nonempty from univ_nonempty) h₀ hh
  exact ⟨extend w,hw⟩

end Plan

end Erdos749.Relay
