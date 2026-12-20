import Erdos749.TridentBasis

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

def Lines (K : Type) [Field K] [Module K V] (s : Finset V) (F : V → W) :=
  ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x ≠ y → F y=F x → F z=F x →
    ∃ r : K, r • (y-x)=z-x

variable [Fintype W] [Fintype (V →ₗ[K] V)]

lemma misses (L : V →ₗ[K] W) (hL : Surjective L) (x : Fin 2 → V) :
    Safe (fun G : V →ₗ[K] V => LinearIndependent K x → atTuple L x G ≠ 0)
      (1 / (Fintype.card W : ℝ)^2) := by
  by_cases hx : LinearIndependent K x
  · simp only [Safe,hx,true_implies,ne_eq,not_not]
    rw [prob_onto (atTuple L x) (tuple_onto L hL hx) (fun u => u=0),prob_count]
    have hh : (@Finset.filter _ (fun f : Fin 2 → W => f=0) (fun _ => Classical.propDecidable _) univ) = {0} := by ext;simp
    rw [hh,card_singleton,Fintype.card_pi_const,Nat.cast_one,Nat.cast_pow]
  simp [Safe,hx,prob]

lemma lines_safe (L : V →ₗ[K] W) (hL : Surjective L) (s : Finset V) :
    Safe (fun G : V →ₗ[K] V => Lines K s (L ∘ G))
      ((s.card:ℝ)^3 / (Fintype.card W : ℝ)^2) := by
  let triples := s ×ˢ s ×ˢ s
  let delta (u : V × V × V) := ![u.2.2-u.1,u.2.1-u.1]
  have hh := safe_each triples (fun u (G : V →ₗ[K] V) =>
    LinearIndependent K (delta u) → atTuple L (delta u) G ≠ 0)
    (fun u _ => misses L hL (delta u))
  have hc : (triples.card:ℝ)*(1/(Fintype.card W:ℝ)^2) =
      (s.card:ℝ)^3/(Fintype.card W:ℝ)^2 := by
    simp only [triples,card_product,Nat.cast_mul]
    ring
  rw [hc] at hh
  apply hh.mono
  intro G hG x hx y hy z hz hn he hf
  by_contra! h
  have ht : (x,y,z) ∈ triples := mem_product.mpr ⟨hx,mem_product.mpr ⟨hy,hz⟩⟩
  apply hG _ ht (linearIndependent_fin2.mpr ⟨sub_ne_zero.mpr hn.symm,h⟩)
  funext i
  fin_cases i
  · change L (G (z-x)) = 0
    rw [map_sub,map_sub,sub_eq_zero]; exact hf
  change L (G (y-x)) = 0
  rw [map_sub,map_sub,sub_eq_zero]; exact he

set_option exponentiation.threshold 9000 in
lemma lines_price (hp : 1 ≤ p) (L : V →ₗ[K] W) (hL : Surjective L)
    (hw : Fintype.card W = p^4100) {s : Finset V} (hs : s.card ≤ p^2501) :
    Safe (fun G : V →ₗ[K] V => Lines K s (L ∘ G)) (1 / (p:ℝ)^201) := by
  apply (lines_safe L hL s).weaken
  rw [hw,Nat.cast_pow,← pow_mul]
  have hh := Nat.pow_le_pow_left hs 3
  rw [← pow_mul] at hh
  exact price_div (by exact_mod_cast hp : 1 ≤ (p:ℝ)) (d:=2501*3)
    (by exact_mod_cast hh) (by decide)

end Erdos749.Trident
