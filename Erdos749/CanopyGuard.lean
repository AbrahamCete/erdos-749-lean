import Erdos749.CanopyCount

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}

namespace Shell

def key (S : Shell c) (s : ℕ) := s * (S.n / s - 3)
def band (S : Shell c) (s : ℕ) := Ico (S.key s + s) (S.key s + 2*s)
def active (S : Shell c) := S.levels.filter fun s => 0 < S.key s

lemma key_div (S : Shell c) (s : ℕ) : s ∣ S.key s := dvd_mul_right _ _

lemma key_low (S : Shell c) (hs : 0 < s) : S.n < S.key s + 4*s := by
  have hh : S.n < s * (S.n/s+1) := by
    rw [mul_add, mul_one]
    have := Nat.div_add_mod S.n s; have := Nat.mod_lt S.n hs
    omega
  have he : S.n/s+1 ≤ S.n/s-3+4 := by omega
  apply hh.trans_le
  simpa only [key, mul_add, mul_comm s 4] using Nat.mul_le_mul_left s he

lemma key_high (h : 0 < S.key s) : S.key s + 3*s ≤ S.n := by
  unfold key at *
  have he : 3 ≤ S.n/s := le_of_not_gt fun hh => by
    rw [Nat.sub_eq_zero_of_le hh.le, mul_zero] at h; omega
  rw [mul_comm 3, ← mul_add, Nat.sub_add_cancel he]
  exact Nat.mul_div_le _ _

lemma key_le (S : Shell c) (s : ℕ) : S.key s ≤ S.n := by
  rcases Nat.eq_zero_or_pos (S.key s) with h | h
  · omega
  · have := key_high h; omega

lemma key_mono (h : T.n ≤ S.n) (s : ℕ) : T.key s ≤ S.key s :=
  Nat.mul_le_mul_left s (Nat.sub_le_sub_right (Nat.div_le_div_right h) _)

lemma key_down (S : Shell c) (hs : c.tower s) (hj : c.tower j) (h : s < j)
    (hp : 0 < S.key j) : S.key j + 2*j ≤ S.key s := by
  have := key_low S hs.pos
  have := key_high hp
  have := (Nat.mul_le_mul_right _ c.high).trans (hs.jump hj h)
  omega

lemma active_info (h : s ∈ S.active) : c.tower s ∧ S.b ≤ s ∧ 0 < S.key s := by
  obtain ⟨hl, hh⟩ := mem_filter.mp h
  exact ⟨(level hl).1, (level hl).2, hh⟩

lemma active_of (hs : c.tower s) (hb : S.b ≤ s) (hp : 0 < S.key s) : s ∈ S.active :=
  mem_filter.mpr ⟨in_levels hs hb (by have := key_high hp; omega), hp⟩

lemma num_active (S : Shell c) : S.active.card ≤ c.D+3 :=
  (card_le_card (filter_subset _ _)).trans S.num_levels

lemma band_iff : i ∈ S.band s ↔ S.key s+s ≤ i ∧ i < S.key s+2*s := mem_Ico

lemma band_card (S : Shell c) (s : ℕ) : (S.band s).card = s := by
  rw [band, Nat.card_Ico]
  omega

lemma band_end (hs : s ∈ S.active) (hi : i ∈ S.band s) : i < S.n := by
  have := key_high (active_info hs).2.2
  have := (band_iff.mp hi).2
  omega

lemma band_near (hi : i ∈ S.band s) (hs : 0 < s) : S.n < i+3*s := by
  have := key_low S hs
  have := (band_iff.mp hi).1
  omega

lemma band_overlap (hs : s ∈ S.active) (hj : j ∈ S.active)
    (hi : i ∈ S.band s) (hi' : i ∈ S.band j) : s = j := by
  obtain ⟨hs, -, hp⟩ := active_info hs
  obtain ⟨hj, -, hq⟩ := active_info hj
  rw [band_iff] at hi hi'
  rcases lt_trichotomy s j with h | h | h
  · have := S.key_down hs hj h hq; omega
  · exact h
  · have := S.key_down hj hs h hp; omega

lemma band_whole (hs : s ∈ S.active) (hl : l ∈ S.leaves)
    (hi : l.Hit i) (hx : i ∈ S.band s) (hj : l.Hit j) : j ∈ S.band s := by
  obtain ⟨hd, hb, -⟩ := active_info hs
  have hn := S.key_low hd.pos
  obtain ⟨ha, he⟩ := band_iff.mp hx
  have h1 := (cut_at hd hb (dvd_add (S.key_div s) dvd_rfl)
    (show S.n ≤ S.key s + s + 8*s by omega)).after hl hi ha
  have h2 := cut_at hd hb (dvd_add (S.key_div s) (dvd_mul_left s 2))
    (show S.n ≤ S.key s + 2*s + 8*s by omega) _ hl (hi.1.trans_lt he)
  exact band_iff.mpr ⟨h1.trans hj.1, hj.2.trans_le h2⟩

end Shell

def Near (T S : Shell c) := T.n ≤ S.n ∧ S.n < T.n + 3*S.b

structure Far (T S : Shell c) (s : ℕ) : Prop where
  live : s ∈ S.active
  first : T.n ≤ S.key s
  last : S.key (c.H*s) < T.n

theorem path (h : T.n ≤ S.n) : Near T S ∨ ∃ s, Far T S s := by
  by_cases hn : S.n < T.n + 3*S.b
  · exact Or.inl ⟨h, hn⟩
  have hb : T.n ≤ S.key S.b := by
    have hh := Nat.mul_div_cancel' S.divides
    have he := Nat.mul_sub S.b (S.n / S.b) 3
    rw [hh, mul_comm S.b 3] at he
    unfold Shell.key
    omega
  let V := S.active.filter fun s => T.n ≤ S.key s
  have hv : V.Nonempty :=
    ⟨S.b, mem_filter.mpr ⟨Shell.active_of S.base le_rfl (T.np.trans_le hb), hb⟩⟩
  obtain ⟨s, hs, hm⟩ := V.exists_max_image id hv
  obtain ⟨ha, he⟩ := mem_filter.mp hs
  refine Or.inr ⟨s, ha, he, ?_⟩
  by_contra! hh
  obtain ⟨ht, hl, -⟩ := Shell.active_info ha
  have hu := Shell.active_of ht.up (hl.trans ht.next.le) (T.np.trans_le hh)
  exact ht.next.not_ge (hm _ (mem_filter.mpr ⟨hu, hh⟩))

end Erdos749.Canopy
