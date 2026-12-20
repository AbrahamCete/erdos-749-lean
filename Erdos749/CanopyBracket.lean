import Erdos749.CanopyInteger

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t z : Tape p}
variable {f f' : Table p} {J : Finset ℕ}
variable {G : Finset (Shell c)} {e N L : ℕ}

def Config.minimum (c : Config) := 5*c.H*c.R + 4

lemma Config.room (c : Config) : c.minimum < 5*c.H*c.R*c.H := by
  have hh := Nat.mul_le_mul_left (5*c.H*c.R) c.high
  have he := Nat.mul_le_mul (Nat.mul_le_mul_left 5 c.high) c.rp
  unfold minimum
  omega

theorem bracket (h : c.minimum ≤ N) : ∃ S : Shell c, S.n ≤ N ∧ N < S.n + 5*c.H*S.b := by
  let P (k : ℕ) := c.minimum * c.H^k ≤ N
  let i := Nat.findGreatest P (N+1)
  have he : c.minimum * c.H^i ≤ N :=
    Nat.findGreatest_spec (Nat.zero_le _) (show P 0 by simpa [P] using h)
  have hm : 0 < c.minimum := by unfold Config.minimum; omega
  have hi : i < N := Nat.lt_two_pow_self.trans_le
    ((Nat.pow_le_pow_left c.big i).trans ((Nat.le_mul_of_pos_left _ hm).trans he))
  have hh : N < c.minimum * c.H^(i+1) := lt_of_not_ge
    (Nat.findGreatest_is_greatest (P := P) (n := N+1) (Nat.lt_succ_self i) (by omega))
  let b := c.H^i
  let A := 5*c.H*c.R*c.H
  have hb : 0 < b := pow_pos c.hp _
  have hx : c.minimum < A := c.room
  let u := min (N/b) (A-1)
  have hu : c.minimum ≤ u :=
    le_min ((Nat.le_div_iff_mul_le hb).mpr he) (by omega)
  let S : Shell c := ⟨i,u,hu, lt_of_le_of_lt (min_le_right _ _) (by
    change A-1 < A
    omega)⟩
  have hu' : u ≤ N/b := min_le_left _ _
  refine ⟨S, (Nat.le_div_iff_mul_le hb).mp hu', ?_⟩
  change N < u*b + 5*c.H*b
  rcases min_choice (N/b) (A-1) with hv | hv
  · have hh' : N < (N/b+1)*b := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
    have h1 := Nat.le_mul_of_pos_left b (Nat.mul_pos (by decide : 0 < 5) c.hp)
    rw [show u = N/b from hv]
    rw [Nat.succ_mul] at hh'
    omega
  · have hx' : c.minimum * c.H^(i+1) = A*b + 4*c.H*b := by
      unfold Config.minimum A b; rw [pow_succ']; ring
    have hu'' : u + 1 = A := by change u = _ at hv; omega
    rw [hx', ← hu'', Nat.succ_mul] at hh
    have h1 := Nat.le_mul_of_pos_left b c.hp
    rw [mul_assoc 4] at hh
    rw [mul_assoc 5]
    omega

def upto (c : Config) (k : ℕ) :=
  (bracket (le_max_left c.minimum ((c.R + 1)*k))).choose

theorem stages (hk : c.minimum ≤ k) :
    (upto c k).n ≤ (c.R+1)*k ∧ c.R*k ≤ (upto c k).n ∧ k ≤ (upto c k).n := by
  have hl := hk.trans (Nat.le_mul_of_pos_left k (Nat.succ_pos c.R))
  have hh : (upto c k).n ≤ max c.minimum ((c.R+1)*k) ∧
      max c.minimum ((c.R+1)*k) < (upto c k).n + 5*c.H*(upto c k).b :=
    (bracket (le_max_left c.minimum ((c.R + 1)*k))).choose_spec
  rw [max_eq_right hl] at hh
  have hu : c.R*k ≤ (upto c k).n := by
    rcases le_total (5*c.H*(upto c k).b) k with h | h
    · rw [Nat.succ_mul] at hh
      omega
    · apply (Nat.mul_le_mul_left c.R h).trans
      apply le_trans _ (upto c k).low
      rw [add_mul]
      exact le_trans (le_of_eq (by ac_rfl : c.R * (5*c.H*(upto c k).b) =
        5*c.H*c.R*(upto c k).b)) (Nat.le_add_right _ _)
  exact ⟨hh.1, hu, (Nat.le_mul_of_pos_left k (by have := c.rp; omega)).trans hu⟩

end Erdos749.Canopy
