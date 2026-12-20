import Erdos749.OrchardPlate

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]
variable {D i j a k : ℕ} {l u v : Leaf} {S : Finset Leaf}
variable {T : Finset (Tape p)} {g : ℕ → ZMod p} {t x y : Tape p}
variable {J w q : ℕ}

structure Palette (g : ℕ → ZMod p) (d J q : ℕ) (X : Finset (Tape p)) : Prop where
  live : X ⊆ words p q
  size : p ^ q ≤ 2 * p ^ (d + 1) * X.card
  safe : ∀ {r : ℕ}, r ≤ J → 0 < d * r → q ≤ d * r → ∀ {T}, T ⊆ X →
    ∀ {t}, Fixed T (flatMix g (d * r) q t) → T.card ≤ J

def pigment (J : ℕ) := 2 * ((J + 1) * (2 ^ J) ^ (J + 1))

theorem Curve.palette (hc : Curve D g) (hp : 2 < p) (hp' : pigment J ≤ p)
    (hd : Dyad d) (hj : 0 < J) (hJ : J ≤ D) (hq : d ∣ q) :
    ∃ X, Palette g d J q X := by
  have hr : (words p (d + 1)).Nonempty := card_pos.mp (by rw [words_card]; positivity)
  have he : 2 * ((Orchard.shelves g d J q).card * (2 ^ J) ^ (J + 1)) ≤
      (words p q).card * (words p (d + 1)).card ^ J := by
    rw [words_card, words_card, ← pow_mul p, add_mul, one_mul, pow_add p]
    calc
      _ ≤ 2 * ((J + 1) * (p ^ (d * J) * p ^ q) * (2 ^ J) ^ (J + 1)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (shelves_size g _ _ _))
      _ = p ^ q * (p ^ (d * J) * pigment J) := by unfold pigment; ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hp'.trans
        (by simpa using Nat.pow_le_pow_right (show 0 < p by omega) hj)))
  obtain ⟨X, hx, hc', hh⟩ := colour (fun _ => hc.shelves hp hd hJ hq) hr he
  rw [words_card, words_card] at hc'
  refine ⟨X, hx, hc', ?_⟩
  intro r hr' hb hl T ht t hf
  rcases T.eq_empty_or_nonempty with h | ⟨x, h⟩
  · simp [h]
  let S := tray g (d * r) q (clip 0 (d * J) t) x
  have hs : S ∈ Orchard.shelves g d J q := mem_biUnion.mpr
    ⟨r, mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hr'), hb, hl⟩,
      mem_image.mpr ⟨(_, x), mem_product.mpr ⟨clip_mem _ _ _, hx (ht h)⟩, rfl⟩⟩
  refine (card_le_card ?_).trans (hh S hs)
  intro y hy
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨hx (ht hy), ?_⟩, ht hy⟩
  rw [flatMix_clip _ _ (Nat.mul_le_mul_left _ hr'), flatMix_clip _ _ (Nat.mul_le_mul_left _ hr')]
  exact hf y hy x h

theorem Curve.palettes (hc : Curve D g) (hp : 2 < p) (hp' : pigment J ≤ p)
    (hj : 0 < J) (hJ : J ≤ D) :
    ∃ X : ℕ → ℕ → Finset (Tape p), ∀ d q, Dyad d → d ∣ q → Palette g d J q (X d q) := by
  have h (d q : ℕ) : ∃ U, Dyad d → d ∣ q → Palette g d J q U := by
    by_cases h : Dyad d ∧ d ∣ q
    · obtain ⟨U, hu⟩ := hc.palette hp hp' h.1 hj hJ h.2
      exact ⟨U, fun _ _ => hu⟩
    exact ⟨∅, fun hd hq => (h ⟨hd, hq⟩).elim⟩
  choose U hU using h
  exact ⟨U, hU⟩

end Erdos749.Orchard
