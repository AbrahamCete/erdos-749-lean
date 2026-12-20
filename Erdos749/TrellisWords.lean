import Erdos749.TrellisCyclic
import Mathlib.Algebra.Field.ZMod

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis


open scoped BigOperators
variable {K V : Type} [Field K] [Fintype K] {p c m : ℕ} {A B : Finset (Finset V)}

lemma Lists.push (h : Lists p A B) {W : Type} (f : V → W) :
    Lists p (A.image (fun s => s.image f)) (B.image (fun s => s.image f)) := by
  refine ⟨card_image_le.trans h.ordinary, card_image_le.trans h.small, ?_, ?_⟩
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    exact card_image_le.trans (h.regular _ ht)
  · intro s hs
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hs
    exact card_image_le.trans (h.rare _ ht)

lemma rate_le {s : Finset V} {W : Type} (f : V → W) :
    rate p (s.image f) ≤ rate p s := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (Nat.cast_le.mpr card_image_le))
    (by norm_num)

variable [AddCommGroup V]

lemma coded (hp : 9 ≤ p) (hK : Fintype.card K = p) (h2 : (2 : K) ≠ 0)
    (hc : 0 < c) (R : Codec V (Deck K) c m) (h : Lists p A B) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (f : Ω → Finset V),
      (∀ w, (f w).card = p^2500) ∧
      (∀ w w', Bound (f w) (f w') (c*m*(limit 750 * limit 625 * limit 1125))) ∧
      ∀ s, s ∈ A ∨ s ∈ B → ∀ t, Light (fun w => (mixed s (f w) t : ℝ))
        ((c : ℝ)*m*limit 1125) ((c : ℝ)*m*rate p s) := by
  obtain ⟨L, hL⟩ := prepare hp hK (h.push R.read)
  refine ⟨Draw K, inferInstance, inferInstance, fun w => R.code (L.layer w), ?_, fun w w' => R.bound (L.cap h2 w w'), ?_⟩
  · intro w
    rw [R.code_card, L.card, hK]
  · intro s hs t
    have hh : s.image R.read ∈ (A.image (fun s => s.image R.read)) ∪
        (B.image (fun s => s.image R.read)) := by
      rw [← image_union]
      exact mem_image_of_mem _ (mem_union.mpr hs)
    have hpos : (0 : ℝ) < limit 1125 := Nat.cast_pos.mpr (limit_pos _)
    exact R.light hpos hc (fun z => (hL _ hh z).weaken hpos (rate_le R.read)) t

variable {N : ℕ} [NeZero N] [Fact p.Prime] {U T : Finset (Finset (ZMod N))}

lemma prime_two (hp : 9 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro he
  have hc : ((2 : ℕ) : ZMod p) = 0 := by simpa
  have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp hc)
  omega

theorem words (hp : 9 ≤ p) (hn : p^5000 ≤ N) (hu : N ≤ c*p^5000) (h : Lists p U T) :
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (f : Ω → Finset (ZMod N)),
      (∀ w, (f w).card = p^2500) ∧
      (∀ w w', Bound (f w) (f w') (c*(2*2^5000)*(limit 750 * limit 625 * limit 1125))) ∧
      ∀ s, s ∈ U ∨ s ∈ T → ∀ t, Light (fun w => (mixed s (f w) t : ℝ))
        ((c : ℝ)*((2*2^5000 : ℕ) : ℝ)*limit 1125)
        ((c : ℝ)*((2*2^5000 : ℕ) : ℝ)*rate p s) := by
  obtain ⟨R⟩ := deck_codec hn hu
  have hc := Nat.pos_of_mul_pos_right ((NeZero.pos N).trans_le hu)
  exact coded (K := ZMod p) (V := ZMod N) (A := U) (B := T)
    hp (ZMod.card p) (prime_two hp) hc R h

end Erdos749.Trellis
