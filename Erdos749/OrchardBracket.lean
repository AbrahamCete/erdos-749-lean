import Erdos749.OrchardSequence

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t : Tape p}
variable {τ σ : Tape p → Tape p}
variable {V : Finset (Tape p)}
variable {U : Finset (Stage c)} {f : Route c p} {e : ℕ}
variable {G N : ℕ}

def Size.R (c : Size) := c.M * c.J
lemma Size.r8 (c : Size) : 8 ≤ c.R := Nat.mul_le_mul c.m4 c.j2

theorem Stage.min_len (S : Stage c) : c.R * S.d ≤ S.n := by
  apply le_trans _ (S.top.trans S.fn)
  unfold Size.R w
  exact le_of_eq (by ac_rfl)

theorem bracket (h : c.R ≤ N) : ∃ S : Stage c, S.n ≤ N ∧ N < S.n + S.d := by
  let P (k : ℕ) := c.R * 2 ^ k ≤ N
  let i := Nat.findGreatest P (N + 1)
  have he : c.R * 2 ^ i ≤ N :=
    Nat.findGreatest_spec (Nat.zero_le _) (show P 0 by simpa [P] using h)
  have hr : 0 < c.R := by have := c.r8; omega
  have hi : i < N := Nat.lt_two_pow_self.trans_le ((Nat.le_mul_of_pos_left _ hr).trans he)
  have hh : N < c.R * 2 ^ (i + 1) := lt_of_not_ge
    (Nat.findGreatest_is_greatest (P := P) (n := N + 1) (Nat.lt_succ_self i) (by omega))
  let d := 2 ^ i
  have hd : 0 < d := by unfold d; positivity
  let w := d * c.J
  have hw : 0 < w := Nat.mul_pos hd c.jp
  have hl : c.M * w ≤ N := by
    have hx : c.M * w = c.R * 2 ^ i := by unfold Size.R w d; ac_rfl
    rwa [hx]
  have hu : N < 2 * c.M * w := by
    have hx : 2 * c.M * w = c.R * 2 ^ (i + 1) := by unfold Size.R w d; rw [pow_succ]; ac_rfl
    rwa [hx]
  let S : Stage c := {
    d := d
    u := N / w
    v := N % w / d
    dy := ⟨i, rfl⟩
    lo := (Nat.le_div_iff_mul_le hw).mpr hl
    hi := (Nat.div_lt_iff_lt_mul hw).mpr hu
    tiny := Nat.div_lt_of_lt_mul (Nat.mod_lt N hw)
  }
  refine ⟨S, ?_⟩
  have hn : S.n = w * (N / w) + d * (N % w / d) := rfl
  change _ ∧ N < S.n + d
  rw [hn]
  have := Nat.div_add_mod N w
  have := Nat.div_add_mod (N % w) d
  have := Nat.mod_lt (N % w) hd
  omega

def upto (c : Size) (k : ℕ) : Stage c :=
  (bracket (N := (c.R + 1) * (k + 1)) (c := c) (by
    rw [Nat.mul_succ]; omega)).choose

lemma upto_spec (c : Size) (k : ℕ) :
    (upto c k).n ≤ (c.R + 1) * (k + 1) ∧
    (c.R + 1) * (k + 1) < (upto c k).n + (upto c k).d :=
  (bracket (N := (c.R + 1) * (k + 1)) (c := c) (by rw [Nat.mul_succ]; omega)).choose_spec

lemma net (h : (c.R + 1) * k < S.n + S.d) : (c.R - 1) * k + S.d ≤ S.n := by
  have hv := S.min_len
  rw [add_mul, one_mul] at h
  have he : c.R - 1 + 1 = c.R := Nat.sub_add_cancel (by have := c.r8; omega)
  have he' := congrArg (· * k) he
  rw [add_mul, one_mul] at he'
  rcases le_total S.d k with hk | hk
  · omega
  have hh := Nat.mul_le_mul_left (c.R - 1) hk
  have hh' : (c.R - 1) * S.d + S.d = c.R * S.d := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, he]
  omega

theorem stages (c : Size) (k : ℕ) (hk : 0 < k) :
    (upto c (k - 1)).n ≤ (c.R + 1) * k ∧
    (c.R - 1) * k + (upto c (k - 1)).d ≤ (upto c (k - 1)).n ∧
    k ≤ (upto c (k - 1)).n := by
  have hh := upto_spec c (k - 1)
  rw [Nat.sub_add_cancel hk] at hh
  have he := net hh.2
  have hv := Nat.le_mul_of_pos_left k (show 0 < c.R - 1 by have := c.r8; omega)
  exact ⟨hh.1, he, by omega⟩

end Erdos749.Orchard
