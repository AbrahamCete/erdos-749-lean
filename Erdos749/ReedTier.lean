import Erdos749.ReedSeed

/-! The two panels may belong to different bands on the width scale.
Bounds are quoted at the new scale, without multiplying the two peaks. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Power

variable {B C : Bed} {f g : Word} {h j k n m : ℕ} {A X Y : Finset ℕ}
    {δ : ℝ} {K : Type*} [Field K] [Fintype K] {H : Place K h}

lemma tag_mono (hj : j ≤ k) : #(tags (width j)) ≤ #(tags (width k)) := by
  rw [card_tags,card_tags]
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide)
    (by unfold width labels; omega)) _

lemma prec_mono (hj : j ≤ k) : precision j ≤ precision k := by
  unfold precision width labels; omega

lemma scale_mono (hj : j ≤ k) : 2^(488*j+1) ≤ 2^(488*k+1) :=
  Nat.pow_le_pow_right (by decide) (by omega)

lemma self_le (hk : 2048 ≤ k) (hj : j ≤ k) (hh : h ≤ 2^(507*k)) :
    2^(488*j+1) * costSelf h (precision k) (width j) ≤ peak k := by
  refine le_trans ?_ (self (by omega) hh)
  have := tag_mono hj
  have := scale_mono hj
  unfold costSelf edgePrice
  gcongr

lemma mix_le (hk : 2048 ≤ k) (hj : j ≤ k) (hh : h ≤ 2^(507*k)) :
    2^(488*j+1) * toll h (precision k) (width j) (width k) ≤ peak k := by
  refine le_trans ?_ (mix (by omega) hh)
  exact Nat.mul_le_mul (scale_mono hj)
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ (tag_mono hj)) _)

def packet (B : Bed) (j : ℕ) (f : Word) := barn B j (f.natDegree/2)

structure Tier (n m j k : ℕ) (A X Y : Finset ℕ) (δ : ℝ) : Prop where
  low : Panel n A (tolerance j δ) (peak j)
  lift : Panel (n*m) X (tolerance j δ + Scale.error (precision k)) (peak k)
  mixed : Ceiling (n*m) X Y (peak k)
  projects : ∀ x ∈ X, x % n ∈ A
  dense : ∀ i ∈ A, ∀ l ∈ A, Near m (fibre n m X i) (fibre n m X l) (Scale.error (precision k))

variable {R : Type*} [CommRing R] [Fintype R] {E : Word →+* R}
  {a : Fin (width j) → R} {b : Fin (width k) → R × K}
  {S : Finset (Vertex (Label (width j)) K)}

theorem tier (c : Dial R n) (d : Dial K m) (hm : n.Coprime m)
    (D : Station E f) (hH : Safe H.read B) (ha : Bright B j f δ E a)
    (hj : j ≤ k) (hk : 2048 ≤ k) (hh : h ≤ 2^(507*k))
    (hA : Panel n (c.atoms (listing E (packet B j f) a)) (tolerance j δ) (peak j))
    (hn : ∀ l ∈ tags (width k), (tag b l).2 ≠ 0)
    (W : Seam H f (packet B j f) (packet C k (f*g)) (tags (width j)) (tags (width k))
      (fun l => (tag b l).2⁻¹) (Scale.error (precision k))
      (2^(488*j+1) * toll h (precision k) (width j) (width k))
      (2^(488*j+1) * costSelf h (precision k) (width j)) S) :
    Tier n m j k (c.atoms (listing E (packet B j f) a))
      ((c.stack d hm).atoms (extension E H (packet B j f) a S))
      ((c.stack d hm).atoms (listing (E.prod H.read) (packet C k (f*g)) b)) δ := by
  have hu : ∀ p ∈ packet B j f, H.read p ≠ 0 := fun _ hp => (barn_safe hH hp).ne_zero
  refine ⟨hA,(c.stack d hm).panel (fun _ hz =>
    (self_cap H D W a hz).trans (self_le hk hj hh))
    (extension_covers H hu ha W (Scale.error_pos _).le),
    (c.stack d hm).roof (fun _ hz => (next_cap H D a b W hn hz).trans (mix_le hk hj hh)),
    ?_,?_⟩
  · intro x hx
    have hpos : 0 < n := by
      rw [← c.card]
      exact_mod_cast unit_pop R
    refine c.mem_atoms.mpr ⟨Nat.mod_lt _ hpos,?_⟩
    rw [(c.same _ _).mpr (Nat.mod_modEq ..)]
    exact project ((c.stack d hm).mem_atoms.mp hx).2
  · intro i hi l hl
    obtain ⟨hi,h₁⟩ := c.mem_atoms.mp hi
    obtain ⟨hl,h₂⟩ := c.mem_atoms.mp hl
    refine c.fibre_near d hm hi hl ?_
    have he := per_pair hu h₁ h₂ W
    rwa [d.card] at he

end Power

end Erdos749.Reed
