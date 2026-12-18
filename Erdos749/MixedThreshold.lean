import Erdos749.MixedUniform

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
Explicit power slice. Endpoints grow through M to N=M^(1+1/(20k)).
Given k, the constants do not grow with the old endpoint.
-/

variable {P k K u L H C : ℕ} {D G : Finset ℕ}

/-- One history obstructs the entire interval of intermediate
enlargements. The upper bound simultaneously covers every history
and uses the unchanged self cap. -/
theorem calibrated.fresh (h : calibrated P u k) (hr : ready K k) :
    (∃ D, stage (P^2) K (allowance K*k) D ∧
      ∀ L, gap K ≤ L → L ≤ 4*u^2 → forced D P L K ((k*u)^(2*k)) k) ∧
    (∀ L, 2*K ≤ L → u^2 ≤ L → L ≤ 4*u^2 →
      ∀ D, stage (P^2) K (allowance K*k) D →
        continuation D P L K (allowance K*k) (4096*volume K*k)) := by
  obtain ⟨D,hd,_,hf⟩ := hostile_prefix h hr
  exact ⟨⟨D,hd,hf⟩,fun _ hg hv hw _ =>
    extend hr h.hk h.hu (hr.2.1.trans h.big) h.hi hv hw hg⟩

theorem power_fresh (hK : 8 ≤ K) (hk : cutoff K ≤ k) (hu : 4*k ≤ u) :
    let P := u^(40*k)
    let M := P^2
    let N := (u^2*P)^2
    N^(20*k) = M^(20*k+1) ∧
    (∀ D, stage M K (allowance K*k) D →
      continuation D P (u^2) K (allowance K*k) (4096*volume K*k)) ∧
    (∃ D, stage M K (allowance K*k) D ∧
      ∀ L, gap K ≤ L → L ≤ u^2 → forced D P L K ((k*u)^(2*k)) k) ∧
    gap K ≤ u^2 ∧ allowance K*k ≤ (k*u)^(2*k) := by
  obtain ⟨hk',hr⟩ := cutoff_ready hK hk
  have h := power_calibration hk' hu
  obtain ⟨⟨D,hd,hf⟩,he⟩ := h.fresh hr
  have hg : gap K ≤ u^2 := by
    have := hr.2.2.1
    unfold allowance at this
    unfold gap
    have := Nat.le_self_pow (by decide : 2 ≠ 0) u
    omega
  exact ⟨(power_gap hK hk hu).1,he _ (gap_big hg) le_rfl (by omega),
    ⟨D,hd,fun L hl hv => hf L hl (by omega)⟩,hg,tolerance hr hk' h.hu⟩

end Erdos749.Mixed
