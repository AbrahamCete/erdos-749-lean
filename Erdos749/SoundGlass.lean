import Erdos749.SoundPrune

/-! The two charts for a new cyclic place. The normalizing coefficient
is the *whole* previous period, including the auxiliary prime. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}
variable {e : ℕ}
variable {S : WordSet I} {C : Finset (Chart I)} {U : Finset (Strip I)}
variable {K : Type} [Field K] [Fintype K] {N c : ℕ}

def wind (d : Dial K N) {c : ℕ} (hc : Nat.Coprime c N) : Dial K N where
  read x := d.read (c*x)
  card := d.card
  unit x := d.unit _
  add x y := by rw [mul_add,d.add]
  same x y := (d.same ..).trans
    ⟨Nat.ModEq.cancel_left_of_coprime hc.symm,fun h => h.mul_left c⟩

namespace Glass
variable (d : Dial K N) {x y : K} {z : ZMod N}

include d in
lemma pos : 0 < N := by
  rw [← d.card]
  exact_mod_cast unit_pop K

lemma nz (n : ℕ) : d.read n ≠ 0 := (d.unit n).ne_zero

def circle (z : ZMod N) := d.read z.val

lemma circle_nat (t : ℕ) : circle d t = d.read t := by
  let : NeZero N := ⟨(pos d).ne'⟩
  rw [circle,ZMod.val_natCast,d.same]
  exact Nat.mod_modEq _ _

lemma circle_inj : Function.Injective (circle d) := by
  let : NeZero N := ⟨(pos d).ne'⟩
  exact fun x y he => ZMod.val_injective N
    (d.within (ZMod.val_lt x) (ZMod.val_lt y) he)

lemma circle_plus (x y : ZMod N) : circle d (x+y) = circle d x * circle d y := by
  let : NeZero N := ⟨(pos d).ne'⟩
  calc
    _ = circle d ((x.val+y.val:ℕ) : ZMod N) := by
      rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    _ = _ := by rw [circle_nat,d.add]; rfl

def index (x : K) := if hx : x ≠ 0 then (d.hit (isUnit_iff_ne_zero.mpr hx)).choose else 0

lemma index_lt (x : K) : index d x < N := by
  unfold index
  split
  · next hx => exact (d.hit (isUnit_iff_ne_zero.mpr hx)).choose_spec.1
  · exact pos d

lemma read_index (hx : x ≠ 0) : d.read (index d x) = x := by
  rw [index,dite_eq_left hx]
  exact (d.hit (isUnit_iff_ne_zero.mpr hx)).choose_spec.2

lemma index_signal (n : ℕ) (he : d.read n = x) : n ≡ index d x [MOD N] :=
  (d.same ..).mp (he.trans (read_index d (he ▸ nz d n)).symm)

lemma index_sum {i j : ℕ} (he : d.read i * d.read j = x) :
    i+j ≡ index d x [MOD N] := index_signal d _ ((d.add ..).trans he)

def orbit (X : Finset K) : Finset (ZMod N) :=
  ((X.erase 0).image (index d)).image Nat.cast

lemma orbit_mem (hz : circle d z ∈ X) : z ∈ orbit d X := by
  have hn := nz d z.val
  refine mem_image.mpr ⟨_,mem_image.mpr ⟨_,mem_erase.mpr ⟨hn,hz⟩,rfl⟩,?_⟩
  apply circle_inj d
  rw [circle_nat,read_index d hn]
  rfl

lemma orbit_size (X : Finset K) : #(orbit d X) ≤ #X :=
  card_image_le.trans (card_image_le.trans (card_le_card (erase_subset ..)))

end Glass

open Glass

variable (d : Dial K N) (hc : Nat.Coprime c N) {x : K}

def phase (a : ℕ) (x : K) := index (wind d hc) (x/d.read a)

lemma phase_lt (a : ℕ) (x : K) : phase d hc a x < N := index_lt ..

lemma phase_prod (a : ℕ) (hx : x ≠ 0) :
    (wind d hc).read (phase d hc a x) = x/d.read a :=
  read_index _ (div_ne_zero hx (nz d a))

lemma phase_ok (a : ℕ) (hx : x ≠ 0) :
    d.read (a + c * phase d hc a x) = x := by
  rw [d.add]
  change d.read a * (wind d hc).read _ = x
  rw [phase_prod d hc a hx,mul_div_cancel₀ _ (nz d a)]

lemma phase_coordinate (a : ℕ) (hx : x ≠ 0) :
    (index d x : ZMod N) = (a:ZMod N) + c*(phase d hc a x : ZMod N) := by
  rw [← Nat.cast_mul,← Nat.cast_add,ZMod.natCast_eq_natCast_iff]
  exact (index_signal d _ (phase_ok d hc a hx)).symm

end Erdos749.Sound
