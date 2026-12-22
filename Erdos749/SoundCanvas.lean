import Erdos749.SoundSlope
import Erdos749.ReedPower

/-! A choice of exponents with room for all heights and all pairs of labels. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}
variable {e : ℕ}

def amp (e : ℕ) := 2^e
def gap (e : ℕ) := 2^(244*e)
def broad (e : ℕ) := 2^(509*e+24)
def roundPrice (e : ℕ) := 2^(509*e+48)
def soloPrice (e : ℕ) := 2^(263*e+48)
def tailPrice (e : ℕ) := 2^(2*e+48)
def margin (e : ℕ) := 4096 * amp e
def credit (e u : ℕ) := 4*(u+8) + margin e

structure Canvas (L : Finset I) (e h : ℕ) : Prop where
  start : 64 ≤ e
  count : #L ≤ 2^(122*e)
  high : h ≤ 2^(507*e)

lemma Safe.group {X W : Type*} {D : Draw X} {F : Finset W} {R : W → Finset X → Prop}
    (hf : #F ≤ 2^k) (he : k + b ≤ a)
    (ht : ∀ i ∈ F, Safe D (R i) (exp (-a))) :
    Safe D (fun S => ∀ i ∈ F, R i S) (exp (-b)) :=
  Safe.book hf (by exact_mod_cast he : (k : ℝ) + b ≤ a) ht

lemma Safe.finish {X W : Type*} {D : Draw X} [Fintype W] {R : W → Finset X → Prop}
    (hf : Fintype.card W ≤ 2^k) (he : k + b ≤ a)
    (ht : ∀ i, Safe D (R i) (exp (-a))) :
    Safe D (fun S => ∀ i, R i S) (exp (-b)) :=
  Safe.volume hf (by exact_mod_cast he : (k : ℝ) + b ≤ a) ht

lemma plenty (e : ℕ) : 2048*e+256 ≤ margin e := by
  have hh := Nat.lt_two_pow_self (n:=e)
  unfold margin amp
  omega

lemma ready (he : 64 ≤ e) : 4*(amp e + margin e) ≤ (amp e)^2 := by
  have hh : 16388 ≤ amp e := Power.relax (show 16388 ≤ 2^15 by decide) (by omega)
  unfold margin
  nlinarith

lemma margin_le (he : 64 ≤ e) : margin e ≤ 2^(2*e) := by
  unfold margin amp
  apply Power.mul (show 4096 ≤ 2^12 by decide) le_rfl (by omega)

lemma gap_pos (e : ℕ) : 0 < gap e := Nat.two_pow_pos _

lemma band_money (he : 64 ≤ e) : 2^(1000*e) ≤ 2^(gap e) := by
  apply Nat.pow_le_pow_right (by decide)
  have := plenty e
  have hs : margin e ≤ gap e := Power.relax (margin_le he) (by omega)
  omega

namespace Canvas
variable (c : Canvas L e h)
include c

lemma levels : #(range (h+1)) ≤ 2^(507*e+1) := by
  rw [card_range]
  exact Power.add c.high (Nat.one_le_two_pow (n:=507*e)) le_rfl

lemma scalar : #(L ×ˢ L) ≤ 2^(244*e) := by
  rw [card_product]
  exact Power.mul c.count c.count (by omega)

lemma saved : reserve (amp e) h #L ≤ 2^(gap e) := by
  have hh := c.levels
  rw [card_range] at hh
  have ha := Power.mul (show 2 ≤ 2^1 by decide)
    (Power.mul c.count (show 66 ≤ 2^7 by decide) le_rfl) le_rfl
  have hb : (amp e)^3 ≤ 2^(3*e) := by rw [amp,← pow_mul,mul_comm]
  unfold reserve
  refine le_trans ?_ (band_money c.start)
  exact Power.mul (Power.mul (Power.mul hh c.count le_rfl)
    (Power.mul ha ha le_rfl) le_rfl) hb (by have := c.start; omega)

lemma combine {P : ℕ → I → I → WordSet I → Prop}
    (ha : ∀ u ≤ h, ∀ i ∈ L, ∀ j ∈ L,
      Safe (toss L (amp e) h) (P u i j) (exp (-(margin e:ℝ)))) :
    Safe (toss L (amp e) h) (fun S => ∀ u ≤ h, ∀ i ∈ L, ∀ j ∈ L, P u i j S)
      (exp (-8)) := by
  have hh : #(range (h+1) ×ˢ (L ×ˢ L)) ≤ 2^(507*e+1+244*e) := by
    rw [card_product]
    exact Power.mul c.levels c.scalar le_rfl
  have hu : 507*e+1+244*e+8 ≤ margin e := by have := plenty e; omega
  have hs := Safe.group (R:=fun z => P z.1 z.2.1 z.2.2) hh hu
    (D:=toss L (amp e) h) (by
      rintro ⟨u,i,j⟩ hz
      obtain ⟨hu,hij⟩ := mem_product.mp hz
      obtain ⟨hi,hj⟩ := mem_product.mp hij
      exact ha u (Nat.lt_succ_iff.mp (mem_range.mp hu)) i hi j hj)
  norm_num only [Nat.cast_ofNat] at hs
  exact hs.weaken fun _ _ h u hu i hi j hj =>
    h (u,i,j) (mem_product.mpr ⟨mem_range.mpr (by omega),mem_product.mpr ⟨hi,hj⟩⟩)

end Canvas

end Erdos749.Sound
