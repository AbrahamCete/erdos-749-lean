import Erdos749.OrchardBinary

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard


structure Size where
  m : ℕ
  j : ℕ
  m2 : 2 ≤ m
  j1 : 1 ≤ j

namespace Size
def M (c : Size) := 2 ^ c.m
def J (c : Size) := 2 ^ c.j
def D (c : Size) := 8 * c.M * c.M * c.J

theorem dyM (c : Size) : Dyad c.M := ⟨_, rfl⟩
theorem dyJ (c : Size) : Dyad c.J := ⟨_, rfl⟩
theorem m4 (c : Size) : 4 ≤ c.M := Nat.pow_le_pow_right (by decide : 0 < 2) c.m2
theorem j2 (c : Size) : 2 ≤ c.J := Nat.pow_le_pow_right (by decide : 0 < 2) c.j1
theorem mp (c : Size) : 0 < c.M := c.dyM.pos
theorem jp (c : Size) : 0 < c.J := c.dyJ.pos
theorem jD (c : Size) : c.J ≤ c.D := Nat.le_mul_of_pos_left _ (by have := c.mp; positivity)
theorem d4 (c : Size) : 4 ≤ c.D := by
  have := c.m4
  have := c.j2
  unfold D
  nlinarith [Nat.le_mul_of_pos_right (8 * c.M * c.M) c.jp]
end Size

structure Stage (c : Size) where
  d : ℕ
  u : ℕ
  v : ℕ
  dy : Dyad d
  lo : c.M ≤ u
  hi : u < 2 * c.M
  tiny : v < c.J

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}
namespace Stage

def w (S : Stage c) := S.d * c.J
def half (S : Stage c) := S.w / 2
def f (S : Stage c) := S.w * S.u
def h (S : Stage c) := S.f - S.w
def t (S : Stage c) := S.d * S.v
def n (S : Stage c) := S.f + S.t
def suffix (S : Stage c) := S.n - S.h
def tip (S : Stage c) : Leaf := ⟨S.f, S.t⟩

theorem dyW (S : Stage c) : Dyad S.w := S.dy.mul c.dyJ
theorem wp (S : Stage c) : 0 < S.w := S.dyW.pos
theorem two (S : Stage c) : 2 * S.d ≤ S.w := by
  rw [mul_comm]; exact Nat.mul_le_mul_left S.d c.j2

theorem w2 (S : Stage c) : 2 ≤ S.w := by have := S.dy.pos; have := S.two; omega
theorem dyH (S : Stage c) : Dyad S.half := (S.dyW.half S.w2).1
theorem hw (S : Stage c) : 2 * S.half = S.w := (S.dyW.half S.w2).2
theorem dw (S : Stage c) : S.d ∣ S.w := dvd_mul_right _ _
theorem dh (S : Stage c) : S.d ∣ S.half :=
  S.dy.dvd S.dyH (by have := S.hw; have := S.two; omega)

theorem wf (S : Stage c) : S.w ∣ S.f := dvd_mul_right _ _
theorem wh (S : Stage c) : S.w ∣ S.h := Nat.dvd_sub S.wf dvd_rfl
theorem hf (S : Stage c) : S.half ∣ S.f := (S.dyH.dvd S.dyW
  (by have := S.hw; omega)).trans S.wf
theorem dt (S : Stage c) : S.d ∣ S.t := dvd_mul_right _ _
theorem below (S : Stage c) : S.t < S.w := Nat.mul_lt_mul_of_pos_left S.tiny S.dy.pos
theorem top (S : Stage c) : c.M * S.w ≤ S.f := by
  rw [mul_comm]; exact Nat.mul_le_mul_left S.w S.lo
theorem four (S : Stage c) : 4 * S.w ≤ S.f :=
  (Nat.mul_le_mul_right _ c.m4).trans S.top
theorem tip_stop (S : Stage c) : S.tip.stop = S.n := rfl
theorem next (S : Stage c) : S.n + S.d ≤ S.f + S.w := by
  unfold n t w; rw [add_assoc]
  exact Nat.add_le_add_left (multiple S.tiny) _
theorem upper (S : Stage c) : S.f + S.w ≤ 2 * c.M * S.w := by
  rw [mul_comm _ S.w, f]
  exact multiple S.hi
theorem nbound (S : Stage c) : S.n < 2 * c.M * S.w :=
  (show S.n < S.f + S.w from Nat.add_lt_add_left S.below _).trans_le S.upper
theorem fn (S : Stage c) : S.f ≤ S.n := Nat.le_add_right _ _
theorem hj (S : Stage c) : S.h + S.w = S.f := Nat.sub_add_cancel (by have := S.four; omega)
theorem hp (S : Stage c) : 0 < S.h := by have := S.hj; have := S.wp; have := S.four; omega
theorem hlt (S : Stage c) : S.h < S.f := by have := S.hj; have := S.wp; omega
theorem hn (S : Stage c) : S.h < S.n := S.hlt.trans_le S.fn
theorem np (S : Stage c) : 0 < S.n := S.hp.trans S.hn
theorem hs (S : Stage c) : S.h + S.suffix = S.n := Nat.add_sub_of_le S.hn.le
theorem big (S : Stage c) : S.w ≤ S.suffix := by
  have := S.hs; have := S.hj; have := S.fn; omega
theorem nf (S : Stage c) : S.n < S.f + S.w := Nat.add_lt_add_left S.below _

end Stage

end Erdos749.Orchard
