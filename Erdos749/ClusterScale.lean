import Erdos749.IndexStages

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Packets.Clusters

variable {h K : ℕ}

open Lift

/-!
Prescribed endpoints, not just endpoints up to a constant factor.
For h requested scales the cap grows linearly with h and with the
reciprocal error. There is only one multiplication of digit costs.
-/

def threshold (h K : ℕ) :=
  max (4^(h+1)) (((emptyStage h K).p^(h+1))^2)

def ready (K Y R : ℕ) := (K+6)*Y*2*R^2

def ceiling (h K : ℕ) := 144 * cap (degree h) K + 48

lemma ceiling_eq (h K : ℕ) : ceiling h K = 144*(64*K+20)*(2*h+4) + 48 := by
  unfold ceiling cap degree
  ring

variable {X Y R : ℕ}

lemma ratio_pos (hy : threshold h K < Y) : 0 < Y := Nat.zero_lt_of_lt hy

lemma ratio_gap (hy : threshold h K < Y) {i : ℕ} (hi : i+1 < h) :
    (4*Y^(i+1))^(h+1) < (Y^(i+1+1))^h := by
  have hp := ratio_pos hy
  have hx : 4^(h+1) < Y := lt_of_le_of_lt (le_max_left _ _) hy
  have ht : 1 ≤ Y := hp
  rw [mul_pow,← pow_mul Y,← pow_mul Y]
  calc
    _ < Y*Y^((i+1)*(h+1)) := Nat.mul_lt_mul_of_pos_right hx (by positivity)
    _ = Y^((i+1)*(h+1)+1) := by rw [pow_succ,mul_comm]
    _ ≤ _ := Nat.pow_le_pow_right ht (by nlinarith)

lemma geometric_indices (hh : 0 < h) (hy : threshold h K < Y) :
    ∃ Z : Stage h K, (∀ a ∈ Z.D, 1 ≤ a) ∧
      (∀ i < h, (holes Z.D ((K+6)*Y^(i+1))).card ≤ 92*Y^(i+1)) := by
  have hp := ratio_pos hy
  have hx : ((emptyStage h K).p^(h+1))^2 < Y := lt_of_le_of_lt (le_max_right _ _) hy
  have ht : ((emptyStage h K).p^(h+1))^2 < (Y^(0+1))^h := by
    rw [pow_one]
    exact hx.trans_le (Nat.le_self_pow hh.ne' _)
  obtain ⟨Z,hz,hs,_⟩ := index_schedule hh (fun i => Y^(i+1))
    (fun _ => by positivity) ht h (fun _ => ratio_gap hy)
  exact ⟨Z,hz,hs⟩

lemma fit_outer (hp : 0 < Y) (hr : 0 < R) (hx : ready K Y R < X) :
    ∃ p : ℕ, p.Prime ∧ R < p ∧ X ≤ (K+6)*Y*modulus p ∧ (K+6)*Y*modulus p ≤ 4*X := by
  obtain ⟨p,hp',h₁,h₂,h₃⟩ := prime_fit (u := (K+6)*Y*2) (by positivity) hr hx
  refine ⟨p,hp',h₁,?_,?_⟩
  · convert h₂ using 1; unfold modulus; ring
  · convert h₃ using 1; unfold modulus; ring

lemma lift_error {p : ℕ} [Fact p.Prime] (L : Slopes p) {D : Finset ℕ}
    (hy : 0 < Y) (h₁ : X ≤ (K+6)*Y*modulus p) (h₂ : (K+6)*Y*modulus p ≤ 4*X)
    {i : ℕ} (hD : (holes D ((K+6)*Y^(i+1))).card ≤ 92*Y^(i+1)) :
    (K+6) * (holes (inflate L D) (X*Y^i)).card ≤ 372*(X*Y^i) := by
  have he : (K+6)*Y^(i+1)*modulus p = (K+6)*Y*modulus p * Y^i := by ring
  have hm : X*Y^i ≤ (K+6)*Y^(i+1)*modulus p := he.symm ▸ Nat.mul_le_mul_right _ h₁
  have hk : (holes D ((K+6)*Y^(i+1))).card + 1 ≤ 93*Y^(i+1) := by
    linarith only [hD,show 0 < Y^(i+1) by positivity]
  have hw := (holes_short (D := inflate L D) hm).trans
    ((inflate_holes _ _ _).trans (Nat.mul_le_mul_right _ hk))
  apply (Nat.mul_le_mul_left (K+6) hw).trans
  linarith only [Nat.mul_le_mul_right (Y^i) h₂,he]

end Erdos749.Packets.Clusters
