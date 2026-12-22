import Erdos749.SoundProduction

/-! Explicit charges, including the cost of the old rows. The number
of distant rows is smaller than their minimum logarithmic separation;
a harmonic sum is not necessary. -/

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


def mature (e c : ℕ) := Key.debt c ≤ 2^(e/4)
def localCap (e : ℕ) := 2^(1001*e)
def nearCap (e : ℕ) := 2^(1001*e+e/4+5)
def farCap (e : ℕ) := 2^(497*e+e/4+5)
def sceneCap (e : ℕ) := 2^(1001*e+e/4+8)
def arcCap (e : ℕ) := 2^(1001*e+e/2)

lemma mature.small (h : mature e c) : c ≤ 2^(e/4) :=
  le_trans (by unfold Key.debt; omega : c ≤ Key.debt c) h

lemma mature.accepted (h : mature e c) : 340*c ≤ 2^e :=
  Power.relax ((show 340*c ≤ Key.debt c by unfold Key.debt; omega).trans h) (by omega)

lemma lines_cost (e : ℕ) : linePrice e ≤ 2^(509*e+57) :=
  Power.mul (show 67*3 ≤ 2^8 by decide)
    (Power.mul (le_refl (2^1)) (le_refl (roundPrice e)) le_rfl) (by omega)

lemma duo_cost (e : ℕ) : Key.duoPrice e ≤ 2^(2*e+70) :=
  Power.mul (show 66 ≤ 2^7 by decide) (Power.mul (show 65 ≤ 2^7 by decide)
    (Power.mul (show 67*3 ≤ 2^8 by decide) (le_refl (tailPrice e)) le_rfl)
    le_rfl) (by omega)

lemma load_cost (h : mature e c) : Key.loadPrice e c ≤ 2^(997*e+e/4+58) :=
  Power.mul (Power.mul (le_refl (2^budget e)) h.small le_rfl) (lines_cost e)
    (by unfold budget; omega)

lemma inside_cost (he : 2048 ≤ e) (h : mature e c) :
    Key.insidePrice e c + Key.fullPrice e c ≤ localCap e := by
  refine Power.add (s:=1000*e+e/4+129) ?_ ?_ (by omega)
  · exact Power.mul (le_refl (2^1)) (Power.mul (show 66 ≤ 2^7 by decide)
      (load_cost h) le_rfl) (by omega)
  · exact Power.mul (le_refl (amp e)) (Power.mul (le_refl (2^1))
      (Power.mul (load_cost h) (duo_cost e) le_rfl) le_rfl) (by omega)

lemma neighbor_cost (he : 2048 ≤ e) (h : mature e c) :
    Key.neighborPrice e c ≤ localCap e :=
  Power.mul (Power.mul (le_refl (2^budget e)) (le_refl (roundPrice e)) le_rfl)
    (Power.mul h.small (Power.mul (le_refl (amp e)) (duo_cost e) le_rfl)
      le_rfl) (by unfold budget; omega)

lemma pay_cap (h : mature e c) (V V' : Key e R) {d r : ℕ}
    (ht : 2^d ≤ 16*V.tax V') (hr : 4+e/4+1002*e ≤ r+d) :
    V.due V' c ≤ 2^r := by
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos d)
  calc
    _ ≤ V.due V' c * (16 * V.tax V') := Nat.mul_le_mul_left _ ht
    _ = 16 * (V.due V' c * V.tax V') := by ring
    _ ≤ 16 * (Key.debt c * scale e) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    _ ≤ 2^(r+d) := Power.mul (le_refl (2^4)) (Power.mul h (le_refl (scale e)) le_rfl) (by omega)
    _ = _ := pow_add ..

lemma near_cost (h : mature e c) (V V' : Key e R) : V.due V' c ≤ nearCap e :=
  pay_cap h V V' (V.tax_large V') (by omega)

lemma far_cost (h : mature e c) (V V' : Key e R)
    (hd : 2^(505*e) ≤ V.lag V') : V.due V' c ≤ farCap e := by
  have ht := Key.delay_floor V.start
  have hh := V.start
  refine pay_cap h V V' (d:=505*e) ?_ (by omega)
  unfold Key.tax
  omega

lemma accumulated (he : 2048 ≤ e) (hn : n ≤ 2^(497*e+1)) :
    localCap e + (nearCap e + localCap e) + n * farCap e ≤ sceneCap e := by
  have hl : localCap e ≤ nearCap e :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hw : n*farCap e ≤ nearCap e := Power.mul hn le_rfl (by omega)
  have hs : 8*nearCap e ≤ sceneCap e := Power.mul (le_refl (2^3)) le_rfl (by omega)
  omega

end Erdos749.Sound
