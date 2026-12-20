import Erdos749.CanopyTrial

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t z : Tape p}
variable {f f' : Table p} {J : Finset ℕ}

def crop (a n : ℕ) (x : Tape p) : Tape p :=
  fun i => if a ≤ i ∧ i < n then x i else 0

def packets (p a n : ℕ) [Fact p.Prime] := tables (Ico a n) (univ : Finset (ZMod p))

lemma packets_card (p a n : ℕ) [Fact p.Prime] : (packets p a n).card = p ^ (n-a) := by
  rw [packets, tables_card, card_univ, ZMod.card, Nat.card_Ico]

lemma crop_in (x : Tape p) (a n : ℕ) : crop a n x ∈ packets p a n := by
  refine tables_mem.mpr ⟨fun _ _ => mem_univ _, ?_⟩
  intro i hi
  rw [mem_Ico] at hi
  exact ite_eq_right hi

lemma crop_eq (x : Tape p) (ha : a ≤ i) (hi : i < n) : crop a n x i = x i :=
  ite_eq_left ⟨ha, hi⟩

lemma crop_words (a n : ℕ) (hx : x ∈ words p m) : crop a n x ∈ words p m := by
  apply in_words.mpr
  intro i hi
  simp [crop, in_words.mp hx i hi]

lemma crop_sub (a n : ℕ) (x y : Tape p) : crop a n x - crop a n y = crop a n (x-y) := by
  ext i
  simp only [crop, Pi.sub_apply]
  split <;> simp

lemma crop_initial (a n : ℕ) (h : clip 0 k x = clip 0 k y) :
    clip 0 k (crop a n x) = clip 0 k (crop a n y) := by
  apply initial_eq.mpr
  intro i hi
  rw [crop, crop, initial_eq.mp h _ hi]

lemma crop_row (x : Tape p) (ha : a ≤ beginAt S s) (hn : S.n ≤ n) :
    S.row s (crop a n x) = S.row s x :=
  Shell.row_eq.mpr fun _ hi he => crop_eq _ (ha.trans hi) (he.trans_le ((S.key_le s).trans hn))

lemma crop_raw (x : Tape p) (g : ℕ → ZMod p) (hc : Cut S k) (ha : a ≤ k) (hn : S.n ≤ n)
    (hi : k ≤ i) : S.raw g (crop a n x) i = S.raw g x i := by
  by_cases hh : i < S.n
  · obtain ⟨l, hl, he⟩ := covered hh
    have hu := hc.after hl he hi
    have hm : l.take (crop a n x) = l.take x :=
      Leaf.take_ext.mpr fun _ hj => crop_eq _ (ha.trans (hu.trans hj.1))
        (hj.2.trans_le ((leaf_all hl).trans hn))
    have ht : l.take (S.raw g (crop a n x)) = l.take (S.raw g x) := by
      rw [Shell.raw_take hl, Shell.raw_take hl, factor, factor, hm]
    exact Leaf.take_ext.mp ht i he
  · rw [in_words.mp (S.raw_mem _ _) _ (le_of_not_gt hh),
      in_words.mp (S.raw_mem _ _) _ (le_of_not_gt hh)]

namespace Far

lemma crop_mixed (h : Far T S s) (hi : anchor T S s ≤ i) :
    mixed T S g (crop (beginAt T s) S.n t) (crop (beginAt T s) S.n x) i =
      mixed T S g t x i := by
  rw [mixed, mixed, Pi.add_apply, Pi.add_apply, crop_sub,
    crop_raw _ _ h.frame.cut h.localized le_rfl hi,
    crop_raw _ _ h.frame.below h.localized h.lt.le hi]

lemma crop_pass (h : Far T S s) (hx : Pass T S s g t z x f) :
    Pass T S s g (crop (beginAt T s) S.n t) (crop (beginAt T s) S.n z)
      (crop (beginAt T s) S.n x) f := by
  constructor
  · intro i ha hi
    have he : T.shift (fine T s) f (crop (beginAt T s) S.n x) i =
        T.shift (fine T s) f x i := by
      apply Shell.shift_same
      intro j hj _
      have hh : beginAt T s ≤ beginAt T j :=
        Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (fine_iff.mp hj).2)) _
      rw [crop_row _ hh h.lt.le]
    rw [middle, Pi.add_apply, h.crop_mixed ha, he,
      crop_eq _ (h.localized.trans ha) (hi.trans h.lt)]
    exact hx.low i ha hi
  · intro i hi
    have ha := h.frame.stop.trans (h.past hi)
    rw [upper, h.crop_mixed ha, crop_sub, crop_row _ h.window.1 le_rfl,
      crop_eq _ (h.localized.trans ha) (Shell.band_end h.live hi)]
    exact hx.high i hi

end Far

end Erdos749.Canopy
