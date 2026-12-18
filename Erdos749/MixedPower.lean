import Erdos749.MixedMinimax

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
Two concrete slices of the uniform theorem. For fixed k the enlarged
endpoint N obeys the exact identity N^(20k)=M^(20k+1), not just an
asymptotic comparison. All bounds on the history are independent of t.
-/

open Filter

variable {P k K u L H : ℕ}

lemma power_calibration (hk : 256 ≤ k) (hu : 4*k ≤ u) :
    calibrated (u^(40*k)) u k := by
  have hk₀ : 0 < k := by omega
  have hu₀ : 0 < u := by omega
  refine ⟨hk,hu₀,?_,?_⟩
  · have hh : 4 ≤ 4^(20*k) := Nat.le_self_pow (by omega) _
    calc
      _ ≤ 4^(20*k)*(k*u)^(20*k) := Nat.mul_le_mul_right _ hh
      _ = (4*k*u)^(20*k) := by rw [← mul_pow,mul_assoc]
      _ ≤ (u*u)^(20*k) := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hu) _
      _ = _ := by rw [← sq,← pow_mul]; ring_nf
  · exact (Nat.pow_le_pow_right hu₀ (by omega : 40*k ≤ 64*k)).trans
      (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ hk₀) _)

/-- Sharp linear inverse-gap dependence, with a hostile near-full
stage that also works for *every* smaller enlargement. -/
theorem power_gap (hK : 8 ≤ K) (hk : cutoff K ≤ k) (hu : 4*k ≤ u) :
    let P := u^(40*k)
    let M := P^2
    let N := (u^2*P)^2
    N^(20*k) = M^(20*k+1) ∧
    (∃ D, stage M K (allowance K*k) D ∧
      ∀ L > 0, L ≤ u^2 → hard D ((L*P)^2) ((L*P)/k^10) ((k*u)^(2*k)) k) ∧
    (∀ H, game P (u^2) K (allowance K*k) H → k ≤ H) ∧
    game P (u^2) K (allowance K*k) (4096*volume K*k) := by
  obtain ⟨hk',hr⟩ := cutoff_ready hK hk
  have h := power_calibration hk' hu
  obtain ⟨D,hd,_,hh⟩ := hard_stage h hr
  refine ⟨?_,⟨D,hd,fun L hl hv => hh L hl (by omega)⟩,minimax h hr le_rfl (by omega)⟩
  rw [← pow_add]
  simp only [← pow_mul]
  ring_nf

/-- At every large enough P there is a *single* near-full stage
obstructing all responses over a range of spans. In particular L=1
gives the log/log-log obstruction with polynomial self tolerance. -/
theorem equal_span (hK : 8 ≤ K) :
    ∀ᶠ P : ℕ in atTop, ∃ k : ℕ, 4*k ≤ log P / log (log P) ∧
      log P / log (log P) ≤ 68*k ∧ P ≤ (k^(2*k))^32 ∧
      (∃ D, stage (P^2) K (allowance K*k) D ∧
        hard D (P^2) (P/k^10) (k^(2*k)) k) ∧
      (∀ H, game P 1 K (allowance K*k) H → k ≤ H) ∧
      game P 1 K (allowance K*k) (4096*volume K*k) := by
  apply eventually_atTop.mpr
  refine ⟨4*(cutoff K*1)^(20*cutoff K),?_⟩
  intro P hp
  obtain ⟨k,hk,h⟩ := calibrate (cutoff_ready hK le_rfl).1 (by decide : 0 < 1) hp
  have hr := (cutoff_ready hK hk).2
  obtain ⟨D,hd,_,ht⟩ := hard_stage h hr
  have hh := h.order (by decide : 1^2 ≤ 1) (by decide)
  simp only [orderScale,one_mul,Nat.cast_one] at hh
  refine ⟨k,hh.1,hh.2,?_,⟨D,hd,?_⟩,minimax h hr (by decide) (by decide)⟩
  · rw [← pow_mul,show 2*k*32 = 64*k by ring]
    simpa using h.hi
  · simpa using ht 1 (by decide) (by decide)

end Erdos749.Mixed
