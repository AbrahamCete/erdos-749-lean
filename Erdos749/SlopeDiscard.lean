import Erdos749.SlopeSpacing

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

variable {F G X : Finset ℕ} {m t : ℚ} {M E : ℝ}

/-!
Discarding the high slopes from a family of exponentially many lines
has an exponentially small cost at the square-root scale.
-/

lemma trace_bound {g : Line} (hf : F ⊆ range N) (hx : X ⊆ range N) (hc : Cap F k)
    (hh : 0 < H) (hN : H ≤ N) (hm : ¬small H g.1) :
    (trace F X g).card^2 * H ≤ 3*2^(k+1)*N := by
  have hc' : BoundedRep F ((2:ℝ)^(k+1)) := by
    intro n
    rw [← ways_eq]
    exact_mod_cast (hc n).le
  have he : (trace F X g).card^2 ≤ (support (trace F X g)).card * 2^(k+1) := by
    exact_mod_cast Width.Blocks.square_count (G := trace F X g) (filter_subset _ _) hc'
  have hu := (Nat.mul_le_mul_right H (trace_sums g hf hx hh hm)).trans
    (show (2*N/H+1)*H ≤ 3*N by rw [add_mul,one_mul]; have := Nat.div_mul_le_self (2*N) H; omega)
  refine (Nat.mul_le_mul_right _ he).trans ?_
  rw [mul_right_comm,mul_right_comm 3]
  exact Nat.mul_le_mul_right _ hu

lemma discard_bound {U : Finset Line} (hf : F ⊆ range N) (hx : X ⊆ range N)
    (hc : Cap F k) (hh : 0 < H) (hN : H ≤ N) (hu : ∀ g ∈ U, ¬small H g.1) :
    (U.biUnion (trace F X)).card^2 * H ≤ U.card^2 * (3*2^(k+1)*N) := by
  by_cases he : U.Nonempty
  · obtain ⟨g,hg,hg'⟩ := exists_max_image U (fun g => (trace F X g).card) he
    have hc' := card_biUnion_le_card_mul U (trace F X) _ hg'
    refine (Nat.mul_le_mul_right H (Nat.pow_le_pow_left hc' 2)).trans ?_
    rw [mul_pow,mul_assoc]
    exact Nat.mul_le_mul_left _ (trace_bound hf hx hc hh hN (hu g hg))
  · simp [not_nonempty_iff_eq_empty.mp he]

lemma discard_scaled {U : Finset Line} (hf : F ⊆ range N) (hx : X ⊆ range N)
    (hc : Cap F k) (hN : 2^(u*r) ≤ N) (hb : 4*R^2 ≤ 2^u)
    (hv : U.card ≤ R^r) (hu : ∀ g ∈ U, ¬small (2^(u*r)) g.1) :
    (U.biUnion (trace F X)).card^2 * 4^r ≤ 3*2^(k+1)*N := by
  have hl : U.card^2*4^r ≤ 2^(u*r) := by
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hv 2)).trans ?_
    rw [mul_comm,← pow_mul R,mul_comm r,pow_mul R,← mul_pow,pow_mul]
    exact Nat.pow_le_pow_left hb r
  by_cases he : U.card = 0
  · simp [card_eq_zero.mp he]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < U.card^2 by positivity)
  have hd := discard_bound hf hx hc (by positivity) hN hu
  rw [mul_left_comm]
  exact (Nat.mul_le_mul_left _ hl).trans hd

lemma discard_budget {U : Finset Line} (hf : F ⊆ range N) (hx : X ⊆ range N)
    (hc : Cap F k) (hN : 2^(u*r) ≤ N) (hb : 4*R^2 ≤ 2^u)
    (hv : U.card ≤ R^r) (hu : ∀ g ∈ U, ¬small (2^(u*r)) g.1)
    (he : 0 < ε) (hm : √(N:ℝ) ≤ M) (hr : 3*(2:ℝ)^(k+1) ≤ ε^2 * 4^r) :
    ((U.biUnion (trace F X)).card:ℝ) ≤ ε*M := by
  have hd : ((U.biUnion (trace F X)).card:ℝ)^2*4^r ≤ 3*2^(k+1)*(N:ℝ) :=
    by exact_mod_cast discard_scaled hf hx hc hN hb hv hu
  have hh : (N:ℝ) ≤ M^2 := by
    simpa using pow_le_pow_left₀ (sqrt_nonneg _) hm 2
  have hp := (sqrt_nonneg _).trans hm
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (4:ℝ)^r)
  refine hd.trans ((mul_le_mul hr hh (by positivity) (by positivity)).trans_eq ?_)
  ring

end Erdos749.Affine
