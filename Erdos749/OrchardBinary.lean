import Erdos749.OrchardPalette

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {d b a i j k m n r : ℕ} {l u v : Leaf} {S : Finset Leaf}

lemma Dyad.mul (hd : Dyad d) (hb : Dyad b) : Dyad (d * b) := by
  obtain ⟨i, rfl⟩ := hd
  obtain ⟨j, rfl⟩ := hb
  exact ⟨i + j, (pow_add _ _ _).symm⟩

lemma Dyad.double (hd : Dyad d) : Dyad (2 * d) :=
  Dyad.mul ⟨1, by decide⟩ hd

lemma Dyad.twice (hd : Dyad d) (hb : Dyad b) (h : d < b) : 2 * d ≤ b := by
  obtain ⟨i, rfl⟩ := hd
  obtain ⟨j, rfl⟩ := hb
  rw [← pow_succ']
  exact Nat.pow_le_pow_right (by decide)
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp h)

lemma Dyad.half (hd : Dyad d) (h : 1 < d) : Dyad (d / 2) ∧ 2 * (d / 2) = d := by
  obtain ⟨i, rfl⟩ := hd
  cases i with
  | zero => simp at h
  | succ i =>
    rw [pow_succ', Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    exact ⟨⟨_, rfl⟩, rfl⟩

lemma gap (hx : d ∣ i) (hy : d ∣ j) (h : i < j) : i + d ≤ j := by
  have hh := Nat.le_of_dvd (show 0 < j - i by omega) (Nat.dvd_sub hy hx)
  omega

structure Binary (l : Leaf) : Prop where
  power : Dyad l.b
  base : l.b ∣ l.a

namespace Binary

lemma pos (h : Binary l) : 0 < l.b := h.power.pos
lemma tip (h : Binary l) : l.b ∣ l.stop := dvd_add h.base dvd_rfl

lemma inside (hl : Binary l) (hu : Binary u) (h : l.b ≤ u.b)
    (hi : l.Hit i) (hj : u.Hit i) : l.Inside u := by
  have hd := hl.power.dvd hu.power h
  exact ⟨le_of_not_gt fun hh => (not_le_of_gt hi.2)
      ((gap hl.base (hd.trans hu.base) hh).trans hj.1),
    le_of_not_gt fun hh => by
      have hh' := gap (hd.trans hu.tip) hl.tip hh
      unfold Leaf.stop at *
      obtain ⟨ha, _⟩ := hi
      obtain ⟨_, hb⟩ := hj
      unfold Leaf.stop at hb
      omega⟩

lemma same (hl : Binary l) (hu : Binary u) (h : l.b = u.b)
    (hi : l.Hit i) (hj : u.Hit i) : l = u :=
  by_contra fun hn => h.not_lt ((hl.inside hu h.le hi hj).strict hn)

lemma no_cross (hl : Binary l) (hd : l.b ∣ i) (h : l.a < i) : l.stop ≤ i :=
  gap hl.base hd h

end Binary

def locate (d j : ℕ) : Leaf := ⟨d * (j / d), d⟩

lemma locate_binary (hd : Dyad d) (i : ℕ) : Binary (locate d i) :=
  ⟨hd, dvd_mul_right _ _⟩

lemma locate_hit (hd : 0 < d) (i : ℕ) : (locate d i).Hit i := by
  unfold Leaf.Hit Leaf.stop locate
  simp only
  have := Nat.div_add_mod i d
  have := Nat.mod_lt i hd
  omega

lemma locate_fits (hd : 0 < d) (hi : i < n) (hn : d ∣ n) :
    (locate d i).stop ≤ n :=
  gap (dvd_mul_right _ _) hn ((locate_hit hd i).1.trans_lt hi)

def stamp (l : Leaf) := 2 * l.stop + l.b

lemma Binary.stamp_dvd (h : Binary l) : l.b ∣ stamp l :=
  dvd_add (dvd_mul_of_dvd_right h.tip 2) dvd_rfl

lemma Binary.stamp_strict (hl : Binary l) (hu : Binary u) (h : l.b < u.b) :
    stamp l ≠ stamp u := by
  intro he
  have hh : 2 * l.b ∣ stamp l := he.symm ▸
    (hl.power.double.dvd hu.power (hl.power.twice hu.power h)).trans hu.stamp_dvd
  have hd : 2 * l.b ∣ l.b := (Nat.dvd_add_iff_right (Nat.mul_dvd_mul_left _ hl.tip)).mpr hh
  exact (not_le_of_gt (show l.b < 2 * l.b from by have := hl.pos; omega))
    (Nat.le_of_dvd hl.pos hd)

theorem Binary.stamp_inj (hl : Binary l) (hu : Binary u) (he : stamp l = stamp u) :
    l = u := by
  have h : l.b = u.b := le_antisymm (le_of_not_gt fun h => hu.stamp_strict hl h he.symm)
    (le_of_not_gt fun h => hl.stamp_strict hu h he)
  unfold stamp Leaf.stop at he
  have hh : l.a = u.a := by omega
  cases l; cases u; simp_all

end Erdos749.Orchard
