import Erdos749.BasaltBox

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

/-- A list of unrelated projections may be queried sequentially.
The cost per extension is four times the direction alphabet, whereas
the test uses only collisions at one label. -/
theorem cascade {p : ℕ → ℕ → ℕ} {Y : ℕ → Finset ℕ} {T : ℕ → ℕ}
    (hG : G ⊆ F) (hg : G.Nonempty) (h0 : F.card ≤ T 0 * G.card)
    (hs : ∀ i < k, Stencil F (p i) (Y i))
    (hl : ∀ i < k, T i * (2*(F.image (p i)).card) ≤ F.card)
    (ht : ∀ i < k, T i * (4*(Y i).card) ≤ T (i+1)) :
    ∃ U, U.Nonempty ∧ F.card ≤ T k * U.card ∧
      ∃ d : Fin k → ℕ, (∀ i : Fin k, d i ∈ Y i.val) ∧ Packing G U d := by
  induction k generalizing G p Y T with
  | zero => exact ⟨G,hg,h0,Fin.elim0,fun i => Fin.elim0 i,trivial_pack G⟩
  | succ k ih =>
    have hp : 0 < T 0 := Nat.pos_of_dvd_of_pos (dvd_mul_right ..)
      (lt_of_lt_of_le (card_pos.mpr (hg.mono hG)) h0)
    have hL : 2*(G.image (p 0)).card ≤ G.card := by
      apply Nat.le_of_mul_le_mul_left _ hp
      exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (card_le_card
        (image_mono _ hG)))).trans ((hl 0 (by omega)).trans h0)
    obtain ⟨E,a,he,ha,fr,hc,_⟩ := chisel hg ((hs 0 (by omega)).subset hG) hL
    have hh : F.card ≤ T 1 * E.card := by
      refine h0.trans ((Nat.mul_le_mul_left _ hc).trans ?_)
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (ht 0 (by omega))
    obtain ⟨U,hu,hc,d,hd,hd'⟩ := ih (p := fun i => p (i+1)) (Y := fun i => Y (i+1))
      (T := fun i => T (i+1)) (fr.left.trans hG) he hh
      (fun i hi => hs _ (by omega)) (fun i hi => hl _ (by omega)) (fun i hi => ht _ (by omega))
    refine ⟨U,hu,hc,Fin.cons a d,?_,fr.insert hd'⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using ha
    | succ i => simpa using hd i

/-- The hypotheses forcing an array cannot survive past the actual
ordered cap, even when the projections were chosen after seeing F. -/
theorem stop {p : ℕ → ℕ → ℕ} {Y : ℕ → Finset ℕ} {T : ℕ → ℕ}
    (hf : F.Nonempty) (h0 : 1 ≤ T 0)
    (hs : ∀ i < k, Stencil F (p i) (Y i))
    (hl : ∀ i < k, T i * (2*(F.image (p i)).card) ≤ F.card)
    (ht : ∀ i < k, T i * (4*(Y i).card) ≤ T (i+1)) : 2^k ≤ height F := by
  obtain ⟨_,hu,_,_,_,hp⟩ := cascade subset_rfl hf (Nat.le_mul_of_pos_left _ h0) hs hl ht
  exact hp.cap hu

end Erdos749.Basalt
