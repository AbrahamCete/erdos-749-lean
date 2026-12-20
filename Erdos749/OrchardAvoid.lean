import Erdos749.OrchardTarget

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]
variable {s : Layout}
open Submodule
variable {D : ℕ}

theorem avoid (g : ℕ → ZMod p) (hd : Dyad d) (he : d * r = n)
    (hn : 0 < n) (hs : Clean r s) (hr : r ≤ D) :
    ∃ B : Finset (Sky p), B.card ≤ toll D ∧ ∀ a : ZMod p, prime p a ∉ B →
      (∀ i < r, (s i).b ≠ 0 → g (d * (s i).b) ≠ 0) → Safe g n d r s a := by
  let z := coordinate p d r s
  let H := slope g n d r s
  obtain ⟨B, hc, hB⟩ := quadratic z H (slope_square g hd he hn hs)
    (show Fintype.card (Fin r) ≤ D by simpa using hr)
  refine ⟨B, hc, fun a ha hg t T hT hm => ?_⟩
  rcases T.eq_empty_or_nonempty with h | ⟨u, hu⟩
  · simp [h]
  rw [← Fintype.card_coe, ← Fintype.card_fin r]
  apply hB (prime p a) ha (Subtype.val : T → Tape p)
  · intro x y heq
    exact Subtype.ext (spot_injective hd he hn hs (hT x.property) (hT y.property) heq)
  intro i
  rw [along_iff]
  by_cases h : (s i.val).b = 0
  · refine ⟨_, constant_flat z (unit d i.val u ^ 2), ?_⟩
    intro x
    have hh := (hm u hu x x.property i.val i.isLt).1 h
    simp only [Pi.add_apply, Pi.pow_apply, Pi.smul_apply, smul_eq_mul, z, H, coordinate,
      spot, slope, h, ↓reduceIte, mul_zero, add_zero, hh]
  let c := orbit p (d * (i.val - (s i.val).a))
      (read (d * (s i.val).b) (mix g n d (s i.val) a t u))
  refine ⟨_, (flat z).smul_mem (prime p (g (d * (s i.val).b)))⁻¹
    ((flat z).sub_mem (constant_flat z c) (spot_affine a t hd he hn hs i)), ?_⟩
  intro x
  have hh := (hm u hu x x.property i.val i.isLt).2 h
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.pow_apply, smul_eq_mul, c, hh]
  exact (slope_formula hd he hn hs i h (hg i.val i.isLt h) a t x).symm

def boards (r : ℕ) : Finset Layout :=
  univ.image fun f : Fin r → Fin (r + 1) × Fin (r + 1) =>
    fun i : ℕ => if h : i < r then ⟨(f ⟨i, h⟩).1.val, (f ⟨i, h⟩).2.val⟩ else ⟨0, 0⟩

lemma boards_card (hr : r ≤ D) : (boards r).card ≤ ((D + 1) * (D + 1)) ^ D := by
  apply card_image_le.trans
  rw [card_univ, Fintype.card_pi_const, Fintype.card_prod, Fintype.card_fin]
  exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.succ_le_succ hr) (Nat.succ_le_succ hr)) _).trans
    (Nat.pow_le_pow_right (by positivity) hr)

lemma Clean.mem (hs : Clean r s) : s ∈ boards r := by
  have ht (i : Fin r) : (s i.val).a < r + 1 ∧ (s i.val).b < r + 1 := by
    by_cases h : (s i.val).b = 0
    · simp [hs.fix i.val (.inr h)]
    have hh := (hs.valid i.val i.isLt h).2.1
    unfold Leaf.stop at hh
    omega
  refine mem_image.mpr ⟨fun i => (⟨_, (ht i).1⟩, ⟨_, (ht i).2⟩), mem_univ _, ?_⟩
  ext i
  by_cases hi : i < r
  · simp [hi]
  · simp [hi, hs.fix _ (.inl (le_of_not_gt hi))]

end Erdos749.Orchard
