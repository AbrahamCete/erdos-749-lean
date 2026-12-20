import Erdos749.OrchardBracket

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

def gain (c : Size) (e : ℕ) := e * (c.R - 1) - 1
def spanBits (c : Size) (e : ℕ) := bits e * (c.R + 1)

lemma gain_pos (c : Size) (he : 0 < e) : 1 ≤ gain c e := by
  have := Nat.le_mul_of_pos_left (c.R - 1) he
  have := c.r8
  unfold gain
  omega

lemma Kit.level (q : Kit c p e) (hf : Granted U q.g f)
    (he : 0 < e) (hk : e * (c.m + 8) ≤ k) (hs : S ∈ U)
    (hl : S.n ≤ (c.R + 1) * k) (hu : (c.R - 1) * k + S.d ≤ S.n) :
    2 ^ (gain c e * k) ≤ (Erdos749.box (q.sequence f U) (2 ^ (spanBits c e * k))).card := by
  have hh : bits e * S.n ≤ spanBits c e * k := by
    rw [spanBits, mul_assoc]
    exact Nat.mul_le_mul_left _ hl
  have h := q.count hf hs (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  have hc : c.m + 8 ≤ (c.R - 1) * k :=
    ((Nat.le_mul_of_pos_left _ he).trans hk).trans
      (Nat.le_mul_of_pos_left _ (by have := c.r8; omega))
  let r := (c.R - 1) * k - (c.m + 8)
  have hr : r + (c.m + 8) = (c.R - 1) * k := Nat.sub_add_cancel hc
  have hl' : gain c e * k ≤ e * r := by
    have hh' := congrArg (e * ·) hr
    rw [mul_add, ← mul_assoc e (c.R - 1)] at hh'
    unfold gain
    rw [Nat.sub_mul, one_mul]
    omega
  have hp := (Fact.out : p.Prime).pos
  calc
    _ ≤ 2 ^ (e * r) := Nat.pow_le_pow_right (by decide) hl'
    _ ≤ p ^ r := by rw [pow_mul]; exact Nat.pow_le_pow_left q.lo r
    _ ≤ _ := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hp (S.d + (c.m + 8)))
      rw [← pow_add]
      exact (Nat.pow_le_pow_right hp (by omega : S.d + (c.m + 8) + r ≤ S.n)).trans h

/-- All large prefixes of one infinite sequence, not just endpoints of a subsequence. -/
theorem Kit.growth (q : Kit c p e) (he : 0 < e) (hm : 64 * c.M ≤ G) (hj : 16 * c.J ≤ G) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2 * G) ∧
      ∀ α : ℝ, α * spanBits c e < gain c e →
        ∀ᶠ N : ℕ in atTop, (N:ℝ) ^ α ≤ ((Erdos749.box A N).card : ℝ) := by
  let L := Far.onset c + e * (c.m + 8) + 1
  apply Cascade.geometric_growth (L := L) (by unfold spanBits bits; exact Nat.succ_le_of_lt (by positivity))
    (gain_pos c he)
  intro B
  let U := (Icc L B).image fun k => upto c (k - 1)
  have hh (S : Stage c) (hs : S ∈ U) : Far.onset c ≤ S.n := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hs
    obtain ⟨hk, -⟩ := mem_Icc.mp hk
    unfold L at hk
    exact (show Far.onset c ≤ k by omega).trans (stages c k (by omega)).2.2
  obtain ⟨f, hf⟩ := grant q.curve q.hp hh
  refine ⟨q.sequence f U, q.cap hf hm hj, ?_⟩
  intro k hk hk'
  have hu : upto c (k - 1) ∈ U := mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk, hk'⟩, rfl⟩
  unfold L at hk
  obtain ⟨hl, hh', -⟩ := stages c k (by omega)
  exact q.level hf he (by omega) hu hl hh'

end Erdos749.Orchard
