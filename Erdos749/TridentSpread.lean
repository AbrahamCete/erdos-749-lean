import Erdos749.TridentGain

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trident
open Trellis Harbor

open scoped BigOperators
open Function
open Page (Covers)
open Erdos749.Packets.Lift (Slopes slopes_exist two_roots)
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


variable {K V W A B E : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable [Fintype W] [Fintype (V →ₗ[K] V)] {s : Finset V}

set_option exponentiation.threshold 5000

lemma point_charge (hp : 2 ≤ p) [Fintype V] [Fintype K] (hK : Fintype.card K = p)
    (L : V →ₗ[K] W) (hL : Surjective L) (hw : Fintype.card W = p^r)
    (hs : s.card ≤ p^2501) (hu : 32 ≤ u)
    (hd : 2501*32+r+32+201 ≤ r*32+u*32) :
    Safe (fun G : V →ₗ[K] V => ∀ z, (cell s (L ∘ G) z).card ≤ p^u)
      (1 / (p : ℝ)^201) := by
  apply (safe_fibres L hL s 32 (p^u)
    (by rw [hK]; exact Nat.pow_le_pow_right (le_trans (by decide : 1 ≤ 2) hp) hu)).weaken
  rw [hw, Nat.cast_pow, Nat.cast_pow]
  exact price_fibre (by exact_mod_cast hp : 2 ≤ (p : ℝ)) (by positivity)
    (d:=2501) (by exact_mod_cast hs) hd

lemma variance_charge (hp : 1 ≤ p) (L : V →ₗ[K] W) (hL : Surjective L)
    (hs : s.card ≤ p^2501) :
    Safe (fun G : V →ₗ[K] V => variance s (L ∘ G) ≤ (p:ℝ)^2721)
      (1 / (p:ℝ)^201) := by
  have hp0 : 0 < (p:ℝ) := by exact_mod_cast hp
  exact (safe_variance L hL s (by positivity)).weaken
    (price_div (by exact_mod_cast hp : 1 ≤ (p : ℝ)) (d:=2501)
      (by exact_mod_cast hs) (by decide))

variable [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
  [Fintype A] [Fintype B] [Fintype K] [Fintype V]

structure Clear (K : Type) [Field K] [Module K V] (p : ℕ) (s : Finset V)
    (F : V → W) (G : V → A) (H : V → B) : Prop where
  start : variance s F ≤ (p:ℝ)^2721
  first : ∀ z, (cell s F z).card ≤ p^1060
  second : ∀ z, (cell s G z).card ≤ p^300
  endgame : Lines K s H

omit [Fintype (V →ₗ[K] V)] in
theorem spread (hp : 9 ≤ p) (hK : Fintype.card K = p)
    (L : V →ₗ[K] W) (hL : Surjective L) (hw : Fintype.card W = p^1500)
    (J : V →ₗ[K] A) (hJ : Surjective J) (ha : Fintype.card A = p^2750)
    (I : V →ₗ[K] B) (hI : Surjective I) (hb : Fintype.card B = p^4100)
    (S : Finset (Finset V)) (hs : S.card ≤ p^200) (hu : ∀ s ∈ S, s.card ≤ p^2501) :
    ∃ G : V ≃ₗ[K] V, ∀ s ∈ S, Clear K p s (L ∘ G) (J ∘ G) (I ∘ G) := by
  let : Fintype (V →ₗ[K] V) := Fintype.ofInjective
    (fun G : V →ₗ[K] V => (G : V → V)) DFunLike.coe_injective
  have hp1 := le_trans (by decide : 1 ≤ 9) hp
  have hp2 := le_trans (by decide : 2 ≤ 9) hp
  have h₁ := safe_family hp1 S hs (fun s (G : V →ₗ[K] V) => variance s (L ∘ G) ≤ (p:ℝ)^2721)
    (fun s h => variance_charge hp1 L hL (hu s h))
  have h₂ := safe_family hp1 S hs
    (fun s (G : V →ₗ[K] V) => ∀ z, (cell s (L ∘ G) z).card ≤ p^1060)
    (fun s h => point_charge hp2 hK L hL hw (hu s h) (by decide) (by decide))
  have h₃ := safe_family hp1 S hs
    (fun s (G : V →ₗ[K] V) => ∀ z, (cell s (J ∘ G) z).card ≤ p^300)
    (fun s h => point_charge hp2 hK J hJ ha (hu s h) (by decide) (by decide))
  have h₄ := safe_family hp1 S hs (fun s (G : V →ₗ[K] V) => Lines K s (I ∘ G))
    (fun s h => lines_price hp1 I hI hb (hu s h))
  have hh := safe_invertible (K := K) (V := V)
  rw [hK] at hh
  have hc : (9 : ℝ) ≤ p := by exact_mod_cast hp
  obtain ⟨G, hg, ⟨h₁,h₂⟩, h₃, h₄⟩ :=
    (hh.both ((h₁.both h₂).both (h₃.both h₄))).choose (by
      have : (0 : ℝ) < p := by linarith
      field_simp
      linarith)
  refine ⟨LinearEquiv.ofBijective G ⟨hg, Finite.injective_iff_surjective.mp hg⟩,?_⟩
  exact fun s h => ⟨h₁ s h,h₂ s h,h₃ s h,h₄ s h⟩

end Erdos749.Trident
