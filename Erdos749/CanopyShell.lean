import Erdos749.OrchardRate

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

/-- Arity and number of expansion levels, independent of the horizon. -/
structure Config where
  H : ℕ
  D : ℕ
  high : 32 ≤ H
  dy : Dyad H
  deep : 1 ≤ D

namespace Config

def R (c : Config) := c.H ^ c.D
def M (c : Config) := c.H ^ (c.D+3)
def limit (c : Config) := (1 + 8*c.H) * c.M
def tower (c : Config) (s : ℕ) := ∃ j : ℕ, s = c.H ^ j

variable {c : Config} {d s : ℕ}
lemma hp (c : Config) : 0 < c.H := by have := c.high; omega
lemma big (c : Config) : 1 < c.H := by have := c.high; omega
lemma rp (c : Config) : 32 ≤ c.R :=
  c.high.trans ((pow_one c.H).symm.le.trans (Nat.pow_le_pow_right c.hp c.deep))
lemma mp (c : Config) : 0 < c.M := pow_pos c.hp _
lemma hm (c : Config) : c.H ≤ c.limit := by
  apply le_trans _ (Nat.le_mul_of_pos_right _ c.mp)
  omega

lemma tower.pos (h : c.tower d) : 0 < d := by
  obtain ⟨i,rfl⟩ := h
  exact pow_pos c.hp _

lemma tower.dyad (h : c.tower d) : Dyad d := by
  obtain ⟨i,rfl⟩ := h
  obtain ⟨m, hm⟩ := c.dy
  exact ⟨m*i, by rw [hm, pow_mul]⟩

lemma tower.up (h : c.tower d) : c.tower (c.H*d) := by
  obtain ⟨i,rfl⟩ := h
  exact ⟨i+1, (pow_succ' _ _).symm⟩

lemma tower.down (h : c.tower d) (hd : 1 < d) :
    ∃ s, c.tower s ∧ d = c.H*s := by
  obtain ⟨i,rfl⟩ := h
  cases i with
  | zero => simp at hd
  | succ i => exact ⟨_, ⟨i,rfl⟩, pow_succ' _ _⟩

lemma tower.jump (hd : c.tower d) (hs : c.tower s) (h : d < s) : c.H*d ≤ s := by
  obtain ⟨i,rfl⟩ := hd
  obtain ⟨j,rfl⟩ := hs
  rw [← pow_succ']
  exact Nat.pow_le_pow_right c.hp ((Nat.pow_lt_pow_iff_right c.big).mp h)

lemma tower.div (hd : c.tower d) (hs : c.tower s) (h : d ≤ s) : d ∣ s :=
  hd.dyad.dvd hs.dyad h

lemma tower.next (hd : c.tower d) : d < c.H*d :=
  (one_mul d).symm.trans_lt (Nat.mul_lt_mul_of_pos_right c.big hd.pos)

end Config

structure Shell (c : Config) where
  e : ℕ
  u : ℕ
  lo : 5*c.H*c.R + 4 ≤ u
  hi : u < 5*c.H*c.R*c.H

variable {c : Config} {S T : Shell c} {s : ℕ}

namespace Shell

def b (S : Shell c) := c.H ^ S.e
def n (S : Shell c) := S.u * S.b
def levels (S : Shell c) :=
  (range (c.D+3)).image fun j => S.b * c.H ^ j

lemma base (S : Shell c) : c.tower S.b := ⟨S.e, rfl⟩
lemma bp (S : Shell c) : 0 < S.b := S.base.pos
lemma low (S : Shell c) : (5*c.H*c.R + 4) * S.b ≤ S.n :=
  Nat.mul_le_mul_right _ S.lo
lemma top (S : Shell c) : S.n < 5*c.H*c.R*c.H * S.b :=
  Nat.mul_lt_mul_of_pos_right S.hi S.bp
lemma many (S : Shell c) : S.n < c.M * S.b := by
  apply S.top.trans_le
  apply Nat.mul_le_mul_right
  have hh : 5 ≤ c.H := by have := c.high; omega
  rw [Config.M, pow_add, pow_succ, pow_two]
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hh))).trans
  unfold Config.R
  exact le_of_eq (by ac_rfl)

lemma bn (S : Shell c) : S.b ≤ S.n := by
  have := S.low
  rw [add_mul] at this
  omega

lemma np (S : Shell c) : 0 < S.n := S.bp.trans_le S.bn
lemma divides (S : Shell c) : S.b ∣ S.n := dvd_mul_left _ _

lemma jump (h : T.b < S.b) : T.n + 4*S.b ≤ S.n := by
  have hh := Nat.mul_le_mul_left (5*c.H*c.R) (T.base.jump S.base h)
  have ht := T.top
  rw [mul_assoc (5*c.H*c.R)] at ht
  have := S.low
  rw [add_mul] at this
  omega

lemma mono (h : T.n ≤ S.n) : T.b ≤ S.b := by
  by_contra! hh
  have := jump hh
  have := T.bp
  omega

lemma inj (h : T.n = S.n) : T = S := by
  have he := le_antisymm (mono h.le) (mono h.ge)
  have h1 : T.e = S.e := (Nat.pow_right_injective c.big) he
  have h2 : T.u = S.u := by
    unfold n at h
    rw [he] at h
    exact Nat.eq_of_mul_eq_mul_right S.bp h
  cases T; cases S
  simp_all

lemma num_levels (S : Shell c) : S.levels.card ≤ c.D+3 :=
  card_image_le.trans (card_range _).le

lemma level (hs : s ∈ S.levels) : c.tower s ∧ S.b ≤ s := by
  obtain ⟨j, -, rfl⟩ := mem_image.mp hs
  refine ⟨⟨S.e+j, (pow_add _ _ _).symm⟩, Nat.le_mul_of_pos_right _ (pow_pos c.hp _)⟩

lemma in_levels (hs : c.tower s) (h : S.b ≤ s) (ht : s ≤ S.n) : s ∈ S.levels := by
  obtain ⟨j,rfl⟩ := hs
  have he : S.e ≤ j := (Nat.pow_le_pow_iff_right c.big).mp h
  have hu : j < (c.D+3) + S.e := by
    apply (Nat.pow_lt_pow_iff_right c.big).mp
    rw [pow_add]
    exact ht.trans_lt S.many
  exact mem_image.mpr ⟨j-S.e, mem_range.mpr (by omega), by
    rw [b, ← pow_add, Nat.add_sub_of_le he]⟩

end Shell

end Erdos749.Canopy
