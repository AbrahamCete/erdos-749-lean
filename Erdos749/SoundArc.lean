import Erdos749.SoundBand

/-! A strict logarithmic power on a single finite set across a
whole positive fraction of its logarithmic scale. -/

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

namespace Production
variable {P : Production e R c}

open AdditiveCombinatorics

def dawn (P : Production e R c) := point R (P.date 0)
def length (P : Production e R c) := P.date P.N - P.date 0

lemma long (P : Production e R c) : scale e ≤ 2*P.length := by
  have hh := P.G.last
  unfold live at hh
  unfold length date N
  rw [P.G.first]
  omega

lemma early (P : Production e R c) : 2^scale e ≤ P.dawn := by
  have hz : 0 < R := Nat.zero_lt_of_lt P.ballast.lower
  unfold dawn point date
  rw [P.G.first]
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right (scale e) (amp e))).trans
    ((Nat.le_mul_of_pos_left _ hz).trans (Nat.le_mul_of_pos_left _ (by decide)))

lemma late (P : Production e R c) : P.dawn ≤ 2^(104*scale e) := by
  have hh := P.G.start
  have hu := scale_lower e
  have hw := amp_le e
  unfold dawn point date
  rw [P.G.first]
  exact Power.mul (show 20 ≤ 2^5 by decide)
    (Power.mul P.ballast.upper le_rfl le_rfl) (by omega)

set_option exponentiation.threshold 2048 in
lemma strength (h : mature e c) (P : Production e R c) (t : ℕ) :
    (sumRep (↑P.cast) t)^2004 ≤ (Nat.log 2 P.dawn)^2003 := by
  apply (Nat.pow_le_pow_left (peak h P t) 2004).trans
  apply le_trans _ (Nat.pow_le_pow_left (Nat.le_log_of_pow_le (by decide) P.early) 2003)
  unfold arcCap scale
  rw [← pow_mul,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma each (P : Production e R c) (hi : i < P.length) :
    #(misses (↑P.cast) (P.dawn*2^i) (2*(P.dawn*2^i))) * 2^e ≤ 48*(P.dawn*2^i) := by
  have hd : P.dawn*2^i = point R (P.date 0+i) := by
    unfold dawn point; rw [pow_add]; ring
  rw [hd]
  apply window _ (Nat.le_add_right _ _)
  unfold length at hi
  omega

end Production

open AdditiveCombinatorics Filter

theorem prepared : ∀ᶠ e in atTop, ∃ R c : ℕ, mature e c ∧ Nonempty (Production e R c) := by
  obtain ⟨c,_,hh⟩ := production
  filter_upwards [eventually_ge_atTop (4*Key.debt c + 2048)] with e he
  have hc : mature e c := le_trans (by omega : Key.debt c ≤ e/4) Nat.lt_two_pow_self.le
  obtain ⟨R,hR⟩ := hh _ (by omega) hc.accepted
  exact ⟨R,c,hc,hR⟩

/-- At each sufficiently large precision, one finite set wins on
all consecutive dyadic bands spanning a power of its starting scale.
The representation cap is for all targets, including outside these bands. -/
theorem arcs : ∀ᶠ e in atTop, ∃ N L : ℕ, ∃ X : Finset ℕ,
    2^scale e ≤ N ∧ N ≤ 2^(104*scale e) ∧ scale e ≤ 2*L ∧
    (∀ t, (sumRep (↑X) t)^2004 ≤ (Nat.log 2 N)^2003) ∧
    ∀ i < L, #(misses (↑X) (N*2^i) (2*(N*2^i))) * 2^e ≤ 48*(N*2^i) := by
  filter_upwards [prepared] with e he
  obtain ⟨R,c,h,⟨P⟩⟩ := he
  exact ⟨P.dawn,P.length,P.cast,P.early,P.late,P.long,P.strength h,fun _ => P.each⟩

end Erdos749.Sound
