import Erdos749.CanopyGuard

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}

lemma Near.base (h : Near T S) : T.b = S.b :=
  le_antisymm (Shell.mono h.1) (le_of_not_gt fun hh => by
    have := Shell.jump hh; have := h.2; omega)

lemma Near.frame (h : Near T S) : Frame T S S.b T.n := by
  have := h.2
  exact ⟨h.1, by omega, S.base, le_rfl, le_rfl,
    by rw [← h.base]; exact T.divides, Or.inl h.base.ge, by omega⟩

def anchor (T S : Shell c) (s : ℕ) :=
  if S.key (c.H*s) + c.H*s ≤ T.n then S.key (c.H*s) else T.key (c.H*s)

def beginAt (T : Shell c) (s : ℕ) := T.n - 10*(c.H*s)
def fine (T : Shell c) (s : ℕ) := T.active.filter fun j => j ≤ s

lemma fine_iff : j ∈ fine T s ↔ j ∈ T.active ∧ j ≤ s := mem_filter
lemma fine_count (T : Shell c) (s : ℕ) : (fine T s).card ≤ c.D+3 :=
  (card_le_card (filter_subset _ _)).trans T.num_active

namespace Far

lemma power (h : Far T S s) : c.tower s := (Shell.active_info h.live).1
lemma base (h : Far T S s) : S.b ≤ s := (Shell.active_info h.live).2.1
lemma high (h : Far T S s) : S.key s + 3*s ≤ S.n :=
  Shell.key_high (Shell.active_info h.live).2.2
lemma lt (h : Far T S s) : T.n < S.n := by
  have := h.power.pos; have := h.first; have := h.high; omega
lemma close (h : Far T S s) : S.n < T.n + 4*(c.H*s) := by
  have := S.key_low h.power.up.pos; have := h.last; omega
lemma guard (_h : Far T S s) : anchor T S s = 0 ∨ anchor T S s + c.H*s ≤ T.n := by
  unfold anchor
  split
  · exact Or.inr ‹_›
  · rcases Nat.eq_zero_or_pos (T.key (c.H*s)) with hx | hx
    · exact Or.inl hx
    · have := Shell.key_high hx; omega

lemma left (h : Far T S s) : T.key (c.H*s) ≤ anchor T S s := by
  unfold anchor
  split
  · exact Shell.key_mono h.lt.le _
  · exact le_rfl

lemma low (h : Far T S s) : T.n < anchor T S s + 4*(c.H*s) :=
  (T.key_low h.power.up.pos).trans_le (Nat.add_le_add_right h.left _)

lemma frame (h : Far T S s) : Frame T S (c.H*s) (anchor T S s) := by
  have := h.guard; have := h.low; have := h.close
  refine ⟨h.lt.le, h.close, h.power.up, h.base.trans h.power.next.le, by omega, ?_,
    Or.inr h.guard, by omega⟩
  unfold anchor
  split <;> apply Shell.key_div

lemma localized (h : Far T S s) : beginAt T s ≤ anchor T S s := by
  have := h.low; unfold beginAt; omega
lemma length (h : Far T S s) : S.n - beginAt T s ≤ 14*(c.H*s) := by
  have := h.close; unfold beginAt; omega

lemma window (h : Far T S s) : beginAt T s ≤ beginAt S s ∧ beginAt S s ≤ anchor T S s := by
  have := h.lt; have := h.frame.endgame; unfold beginAt; omega

lemma wins (h : Far T S s) (hj : j ∈ S.active) (hi : i ∈ S.band j)
    (ht : i < T.n) : c.H*s ≤ j := by
  obtain ⟨hj, -, -⟩ := Shell.active_info hj
  apply h.power.jump hj
  have := Shell.band_near hi hj.pos
  have := h.first; have := h.high
  omega

lemma past (h : Far T S s) (hi : i ∈ S.band s) : T.n ≤ i := by
  have := h.first; have := (Shell.band_iff.mp hi).1; omega

lemma suffix (h : Far T S s) (hj : j ∈ fine T s) (hi : i ∈ T.band j) :
    anchor T S s ≤ i ∧ i < T.n := by
  obtain ⟨ha, he⟩ := fine_iff.mp hj
  have := Shell.band_near hi (Shell.active_info ha).1.pos
  have := h.guard
  have := Nat.mul_le_mul_right s c.high
  exact ⟨by omega, Shell.band_end ha hi⟩

lemma lower (h : Far T S s) (hj : j ∈ T.active) (hi : i ∈ T.band j)
    (ht : i < anchor T S s) : c.H*s ≤ j := by
  apply h.power.jump (Shell.active_info hj).1
  exact lt_of_not_ge fun he => ht.not_ge (h.suffix (fine_iff.mpr ⟨hj,he⟩) hi).1

lemma settled (h : Far T S s) (hj : j ∈ S.active) (hi : i ∈ S.band j)
    (ht : i < T.n) : S.key j ≤ anchor T S s := by
  rcases (h.wins hj hi ht).eq_or_lt with rfl | he
  · have := (Shell.band_iff.mp hi).1
    rw [anchor, ite_eq_left (by omega)]
  · have := h.frame.endgame
    have := Shell.key_high (Shell.active_info hj).2.2
    have := (Nat.mul_le_mul_right _ c.high).trans
      (h.power.up.jump (Shell.active_info hj).1 he)
    omega

lemma stationary (h : Far T S s) (hj : j ∈ T.active) (he : s < j) :
    T.key j ≤ anchor T S s := by
  obtain ⟨hj, -, hp⟩ := Shell.active_info hj
  rcases (h.power.jump hj he).eq_or_lt with rfl | hh
  · exact h.left
  · exact (Nat.le_add_right _ _).trans ((T.key_down h.power.up hj hh hp).trans h.left)

lemma not_tiny (h : Far T S s) (he : s ≤ 2*T.n) : S.n ≤ T.b * c.limit := by
  have hh := Nat.mul_le_mul_left c.H he
  apply h.close.le.trans
  calc
    T.n + 4*(c.H*s) ≤ (1+8*c.H)*T.n := by nlinarith
    _ ≤ (1+8*c.H) * (c.M*T.b) := Nat.mul_le_mul_left _ T.many.le
    _ = _ := by unfold Config.limit; ac_rfl

end Far

end Erdos749.Canopy
