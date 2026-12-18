import Erdos749.TranslateSplit

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

/-!
Fixed branching by copies, shifts and common dilations permits only
subexponential growth at a fixed cap. The sets may be pruned arbitrarily;
even the shifts and dilations may change from stage to stage.
-/

variable {Z : ℕ → Finset ℕ} {u : ℕ}

def Rate (Z : ℕ → Finset ℕ) (p a b D : ℕ) :=
  ∀ j : ℕ, (Z (b*j)).card ≤ D*(p^2)^(a*j)

lemma branch_size (h : Branch Z p) {j n : ℕ} (hj : j ≤ n) :
    (Z n).card ≤ (Z j).card * p^(n-j) := by
  obtain ⟨S,U,hs,hu,he⟩ := branch_cover h hj
  exact ((card_le_card he).trans card_add_le).trans (Nat.mul_le_mul hs hu)

theorem sparse_subfamily (hD : 0 < D) (h : Branch Z p) (hm : Rate Z p a b D)
    (hf : F ⊆ Z (extent a b k*s)) (hc : Cap F k) :
    F.card ≤ 3^k * D * (p^2)^(cost a b k*s) := by
  induction k generalizing F s with
  | zero => simpa [cost,saving] using (cap_one hc).trans hD
  | succ k ih =>
    let j := saving a b (k+1)*s
    let B := 3^k * D * (p^2)^(cost a b k*((a+b)*s))
    have hj : extent a b (k+1)*s = b*j + b*a^(k+1)*s := by
      unfold extent j
      rw [← saving_add a b (k+1)]
      ring
    obtain ⟨S,U,hs,hu,he⟩ := branch_cover h
      (show b*j ≤ extent a b (k+1)*s by rw [hj]; omega)
    rw [hj,Nat.add_sub_cancel_left] at hu
    have hu' : U.card^2 ≤ (p^2)^(b*a^(k+1)*s) :=
      (Nat.pow_le_pow_left hu 2).trans_eq (by rw [← pow_mul,mul_comm, pow_mul])
    have h₁ : S.card ≤ D*(p^2)^(cost a b (k+1)*s) := by
      simpa only [cost,mul_assoc,j] using hs.trans (hm j)
    have h₂ (G) (hg : G ⊆ F) (hg' : Cap G k) : G.card ≤ B := by
      refine ih (s := (a+b)*s) ?_ hg'
      have ht : extent a b k*((a+b)*s) = extent a b (k+1)*s := by
        rw [extent,extent,pow_succ]
        ring
      rw [ht]
      exact hg.trans hf
    have h₃ : U.card^2*B ≤ 3^k*D*(p^2)^(cost a b (k+1)*s) := by
      apply (Nat.mul_le_mul_right B hu').trans_eq
      unfold B
      rw [mul_left_comm,← pow_add,next_cost]
    refine (translate_split (hf.trans he) hc h₂).trans ?_
    have h₄ : D*(p^2)^(cost a b (k+1)*s) ≤ 3^k*D*(p^2)^(cost a b (k+1)*s) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
    rw [mul_assoc 2,pow_succ' 3]
    linarith only [h₁,h₃,h₄]

lemma branch_improves (h : Branch Z p) (hc : ∀ n, Cap (Z n) k) :
    Improves (Rate Z p) k := by
  constructor
  · refine ⟨(Z 0).card+1,by omega,?_⟩
    intro j
    rw [one_mul]
    have he := branch_size h (Nat.zero_le j)
    rw [Nat.sub_zero] at he
    exact he.trans (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left
      (Nat.le_self_pow (by decide : 2 ≠ 0) p) _))
  · intro a b D _ hD hm
    exact ⟨3^k*D,by positivity,fun j => sparse_subfamily hD h hm Subset.rfl (hc _)⟩

theorem branch_subexponential (hp : 0 < p) (h : Branch Z p)
    (hc : ∀ n, Cap (Z n) k) (hu : 0 < u) :
    ∃ B : ℕ, ∀ n : ℕ, (Z n).card ^ u ≤ B*(p^2)^n := by
  obtain ⟨a,b,D,hb,_,hm,ht⟩ := (branch_improves h hc).any hu
  refine ⟨D^u*(p^b)^u,?_⟩
  intro n
  let j := n/b
  have hj : b*j ≤ n := Nat.mul_div_le _ _
  have hl : n-b*j < b := by
    have he : n%b + b*j = n := Nat.mod_add_div n b
    have := Nat.mod_lt n hb
    omega
  have he := (branch_size h hj).trans (Nat.mul_le_mul (hm j) (Nat.pow_le_pow_right hp hl.le))
  apply (Nat.pow_le_pow_left he u).trans
  rw [mul_pow,mul_pow,← pow_mul (p^2),mul_right_comm _ _ ((p^b)^u)]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_right (by positivity)
  rw [mul_right_comm]
  exact (Nat.mul_le_mul_right _ ht).trans hj

end Erdos749.Projection
