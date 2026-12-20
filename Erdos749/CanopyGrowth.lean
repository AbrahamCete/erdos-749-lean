import Erdos749.CanopyBracket

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t z : Tape p}
variable {f f' : Table p} {J : Finset ℕ}
variable {G : Finset (Shell c)} {e N L : ℕ}

def gain (c : Config) (e : ℕ) := e*c.R
def spanBits (c : Config) (e : ℕ) := bits e * (c.R+1)
def rate (c : Config) : ℝ := 1/2 - 1/(2*((c.R:ℝ)+1))

lemma Kit.level (q : Kit c p e) (f : Table p) (hs : S ∈ G)
    (hl : S.n ≤ (c.R+1)*k) (hu : c.R*k ≤ S.n) :
    2^(gain c e * k) ≤ (Erdos749.box (q.sequence f G) (2^(spanBits c e * k))).card := by
  have hh : bits e * S.n ≤ spanBits c e * k := by
    rw [spanBits, mul_assoc]
    exact Nat.mul_le_mul_left _ hl
  have h := q.count f hs (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  rw [gain, mul_assoc, pow_mul]
  exact ((Nat.pow_le_pow_left q.lo _).trans
    (Nat.pow_le_pow_right (Fact.out : p.Prime).pos hu)).trans h

theorem Kit.growth (q : Kit c p e) (he : 0 < e) (hm : c.cap ≤ L) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*L) ∧
      ∀ α : ℝ, α * spanBits c e < gain c e →
        ∀ᶠ N : ℕ in atTop, (N:ℝ) ^ α ≤ ((Erdos749.box A N).card : ℝ) := by
  let J := c.minimum + c.M
  apply Cascade.geometric_growth (L := J)
    (by unfold spanBits bits; exact Nat.succ_le_of_lt (by positivity))
    (Nat.mul_pos he (by have := c.rp; omega))
  intro B
  let U := (Icc J B).image (upto c)
  have hh (S : Shell c) (hs : S ∈ U) : c.M ≤ S.n := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hs
    obtain ⟨hk, -⟩ := mem_Icc.mp hk
    unfold J at hk
    exact (show c.M ≤ k by omega).trans (stages (c := c) (k := k) (by omega)).2.2
  obtain ⟨f, hf⟩ := grant q.curve q.hp hh
  refine ⟨q.sequence f U, fun N => (q.cap hf N).trans (Nat.mul_le_mul_left _ hm), ?_⟩
  intro k hk hk'
  have hu : upto c k ∈ U := mem_image.mpr ⟨k, mem_Icc.mpr ⟨hk, hk'⟩, rfl⟩
  unfold J at hk
  obtain ⟨hl, hh', -⟩ := stages (c := c) (k := k) (by omega)
  exact q.level f hu hl hh'

variable {α : ℝ}

lemma fits (hα : α < rate c) : ∃ e ≥ cost c, 0 < e ∧ α * spanBits c e < gain c e := by
  let δ := (c.R:ℝ) - 2*α*(c.R+1)
  have hd : 0 < δ := by
    have hh : 1/(2*((c.R:ℝ)+1)) < 1/2-α := by unfold rate at hα; linarith
    rw [div_lt_iff₀ (by positivity)] at hh
    unfold δ
    linarith
  obtain ⟨j, hj⟩ := exists_nat_gt ((8*α*(c.R+1))/δ)
  let e := j + cost c + 1
  have he : 0 < e := by unfold e; omega
  have hh : (8*α*(c.R+1))/δ < e :=
    hj.trans_le (by exact_mod_cast (show j ≤ e by unfold e; omega))
  rw [div_lt_iff₀ hd] at hh
  refine ⟨e, by unfold e; omega, he, ?_⟩
  rw [spanBits, gain, bits]
  push_cast
  unfold δ at hh
  linarith

/-- All sufficiently large prefixes of one infinite sequence, with a fixed global cap.
Here the denominator of the deficit grows like H^D, but the cap grows only
exponentially in H+D. -/
theorem power_growth (hm : c.cap ≤ L) (hα : α < rate c) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 2*L) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨e, he, he', ha⟩ := fits hα
  obtain ⟨p, hp, ⟨q⟩⟩ := kit he
  obtain ⟨A, hA, hc, hg⟩ := q.growth he' hm
  exact ⟨A, hA, hc, hg α ha⟩

end Erdos749.Canopy
