import Erdos749.ReedRung

/-! Any fresh admissible prime degree works. The current integer seed
does not have to be changed after the next degree is revealed. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Power

variable {S A : Finset ℕ} {D h q : ℕ}

theorem first (hq : 2048 ≤ q) : ∃ A, Rung q {2^(1002*q)} A := by
  let D := 2^(1002*q)
  have he : q ≤ D := (le_trans (by omega) (Nat.lt_two_pow_self (n:=1002*q)).le)
  have hd : 64 ≤ D := le_trans (by decide) (hq.trans he)
  obtain ⟨hf,hf'⟩ := point_ok hd
  have hh : index D = q := at_power _
  obtain ⟨A,hA⟩ := sow_seed hf (reserved hd le_rfl) (reserve_clean D) hq
    (by rw [hf']) (by rw [hf']; exact Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨A,hq,?_,?_,?_,?_⟩
  · simpa only [load,sum_singleton] using hh.ge
  · simpa only [mem_singleton,forall_eq] using he
  · intro d hd
    exact Or.inr ⟨_,mem_singleton.mp hd⟩
  · change Seed (reserve (load {D})) (index (load {D})) (chart {D}) (length {D}) A (spent {D})
    simpa only [load,chart,length,spent,sum_singleton,prod_singleton,hf',hh] using hA

theorem Rung.advance (W : Rung q S A) (hh : Fresh S h) :
    ∃ X Y, Tier (length S) (period h) (index (load S)) (index (load S+h)) A X Y (spent S) ∧
      Rung q (insert h S) Y := by
  have hl := W.big hh
  have hi : 64 ≤ h := le_trans (by decide) (W.start.trans hl)
  obtain ⟨hg,hg'⟩ := point_ok hi
  have he : (chart S * point h).natDegree = load S + h := by
    have hu := W.seed.model
    obtain ⟨_,_,_,_,_,_,D,_⟩ := hu
    rw [natDegree_mul D.monic.ne_zero hg.ne_zero,chart_degree W.solid,hg']
  obtain ⟨hb,hk⟩ := grows W.pos.ne' hh.max
  have hr := index_mono (Nat.le_add_right (load S) h)
  have hs : 256 * precision (index (load S+h)) ≤ h :=
    (Nat.mul_le_mul_left _ (prec_mono hk)).trans ((precision_small W.late).trans hh.min)
  have hn : (length S).Coprime (period (point h).natDegree) := by
    rw [hg']
    exact length_separate W.prime hi hh.prime hh.outside
  obtain ⟨X,Y,ht,hy⟩ := W.seed.reset (reserve_clean (load S+h))
    (reserve_mono (Nat.le_add_right ..)) hg (reserved hi hb)
    (chart_separate W.solid hi hh.outside) hn hr
    (he.symm ▸ low (show load S+h ≠ 0 by omega)) (by rw [he]; exact (high _).le)
    (by rwa [hg']) (by rw [hg']; exact relax hh.max (Nat.mul_le_mul_left _ hr))
  rw [hg'] at ht hy
  have hL : load (insert h S) = load S+h := by rw [load,sum_insert hh.outside,add_comm]; rfl
  refine ⟨X,Y,ht,W.start,?_,?_,?_,?_⟩
  · rw [hL]; exact W.band.trans hr
  · intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact hl
    exact W.large _ hd
  · intro d hd
    rcases mem_insert.mp hd with rfl|hd
    · exact Or.inl hh.prime
    exact W.prime _ hd
  · rw [hL,chart,prod_insert hh.outside,mul_comm (point h),length,prod_insert hh.outside,
      mul_comm (period h),spent,sum_insert hh.outside,add_comm (Scale.error h)]
    exact hy

end Power

end Erdos749.Reed
