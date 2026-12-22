import Erdos749.ReedLink

/-! An infinite chain of consecutive near-complete switches. The
subpower on the cap applies to each edge, not to the union of the chain. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Power

variable {S A : Finset ℕ} {h q : ℕ} {ε : ℝ}

set_option exponentiation.threshold 512 in
theorem Rung.link (W : Rung q S A) (he : 11 * Scale.error q < ε) (hh : Fresh S h) :
    ∃ X Y, Rung q (insert h S) Y ∧
      Link (length S) (length (insert h S)) h (peak (index (load (insert h S)))) A X Y ε := by
  obtain ⟨X,Y,T,U⟩ := W.advance hh
  have hw := W.big hh
  have hl : 64 ≤ h := le_trans (by decide) (W.start.trans hw)
  have hp := period_pos (le_trans (by decide) hl)
  have hd : 1 < period h := by
    refine lt_of_lt_of_le ?_ (period_floor (by omega))
    exact one_lt_pow₀ (by decide) (by omega)
  have hi : load (insert h S) = load S + h := by rw [load,sum_insert hh.outside,add_comm]; rfl
  have hm : length (insert h S) = length S * period h := by
    rw [length,prod_insert hh.outside,mul_comm]; rfl
  have hu : Scale.error (precision (index (load S + h))) ≤ Scale.error q := by
    apply smaller
    have := U.band
    rw [hi] at this
    unfold precision width labels
    omega
  refine ⟨X,Y,U,?_⟩
  rw [hi,hm]
  exact ⟨rfl,hh.prime,(gap_estimate W.pos.ne' hh.max).trans
    (Nat.pow_le_pow_left (log_length W.solid) 169),
    lt_mul_of_one_lt_right (length_pos W.solid) hd,
    panel_mono T.lift (by linarith [budget W]),T.mixed,projection T hp,
    fun i hi l hl => near_mono (T.dense i hi l hl) (by linarith [Scale.error_pos q])⟩

abbrev Stage (q : ℕ) := {z : Finset ℕ × Finset ℕ // Rung q z.1 z.2}

structure Chain (ε : ℝ) (N H P : ℕ → ℕ) (A X : ℕ → Finset ℕ) : Prop where
  positive : ∀ i, 0 < N i
  power : ∀ i, (P i)^334 ≤ (2 * Nat.log 2 (N i))^333
  settled : ∀ i, Panel (N i) (A i) ε (P i)
  reset : ∀ i, Link (N i) (N (i+1)) (H i) (P (i+1)) (A i) (X i) (A (i+1)) ε

/-- All the sets here are sets of ordinary nonnegative integer representatives.
No claim is made for mixing a new representative with the entire past. -/
theorem rolling (hε : 0 < ε) :
    ∃ N H P A X, Chain ε N H P A X := by
  obtain ⟨q,hq,he⟩ := precise hε
  obtain ⟨A,hA⟩ := first hq
  let start : Stage q := ⟨(_,A),hA⟩
  have hh (v : Stage q) : ∃ (w : Stage q) (h : ℕ) (X : Finset ℕ),
      Link (length v.val.1) (length w.val.1) h (peak (index (load w.val.1)))
        v.val.2 X w.val.2 ε := by
    obtain ⟨h,hh⟩ := v.property.fresh
    obtain ⟨X,Y,hY,hX⟩ := v.property.link he hh
    exact ⟨⟨(_,Y),hY⟩,h,X,hX⟩
  choose step H X hs using hh
  let T (i : ℕ) : Stage q := Nat.rec start (fun _ => step) i
  refine ⟨fun i => length (T i).val.1,fun i => H (T i),
    fun i => peak (index (load (T i).val.1)),fun i => (T i).val.2,fun i => X (T i),
    fun i => length_pos (T i).property.solid,fun i => price_ok (T i).property,
    fun i => panel_mono (T i).property.seed.panel ?_,fun i => hs (T i)⟩
  linarith [budget (T i).property,Scale.error_pos q]

end Power

end Erdos749.Reed
