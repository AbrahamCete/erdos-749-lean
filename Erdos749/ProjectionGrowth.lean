import Erdos749.ProjectionSplit

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

/-!
Suppose F meets at most D·p^(a j) classes modulo p^(b j). For cap
< 2^(k+1), the exponent a/b drops to (a/b)(1−(a/(a+b))^k).
All thresholds and exponents below are integral.
-/

def extent (a b k : ℕ) := b*(a+b)^k
def saving (a b k : ℕ) := (a+b)^k - a^k
def cost (a b k : ℕ) := a * saving a b k

def Thin (F : Finset ℕ) (p a b D : ℕ) := ∀ j : ℕ,
  modCount F (p^(b*j)) ≤ D*p^(a*j)

lemma saving_add (a b k : ℕ) : saving a b k + a^k = (a+b)^k :=
  Nat.sub_add_cancel (Nat.pow_le_pow_left (by omega) _)

lemma next_saving (a b k : ℕ) :
    saving a b (k+1) = b*a^k + (a+b)*saving a b k := by
  apply Nat.add_right_cancel (m := a^(k+1))
  rw [saving_add,pow_succ',pow_succ' a]
  have h := saving_add a b k
  rw [← h]
  ring

lemma next_cost (a b k s : ℕ) :
    b*a^(k+1)*s + cost a b k*((a+b)*s) = cost a b (k+1)*s := by
  rw [cost,cost,next_saving,pow_succ]
  ring

theorem finite_projection (hp : 0 < p) (hD : 0 < D)
    (hf : F ⊆ range (p^(extent a b k*s))) (hc : Cap F k) (hm : Thin F p a b D) :
    F.card ≤ 3^k * D * p^(cost a b k*s) := by
  induction k generalizing F s with
  | zero =>
    simpa [cost,saving] using (cap_one hc).trans hD
  | succ k ih =>
    let q := p^(b*(saving a b (k+1)*s))
    let T := p^(b*a^(k+1)*s)
    let B := 3^k * D * p^(cost a b k*((a+b)*s))
    have hq : 0 < q := by unfold q; positivity
    have he : q*T = p^(extent a b (k+1)*s) := by
      unfold q T extent
      rw [← pow_add]
      congr 1
      rw [← saving_add a b (k+1)]
      ring
    have h₁ : modCount F q ≤ D*p^(cost a b (k+1)*s) := by
      simpa only [cost,mul_assoc] using hm (saving a b (k+1)*s)
    have h₂ (G) (hg : G ⊆ F) (hg' : Cap G k) : G.card ≤ B := by
      apply ih (s := (a+b)*s) _ hg'
      · exact fun j => (mod_mono hg _).trans (hm j)
      · have hu : extent a b k*((a+b)*s) = extent a b (k+1)*s := by
          rw [extent,extent,pow_succ]
          ring
        rw [hu]
        exact hg.trans hf
    have h₃ : T*B = 3^k*D*p^(cost a b (k+1)*s) := by
      unfold T B
      rw [mul_left_comm,← pow_add,next_cost]
    refine (projection_split hq (by rw [he]; exact hf) hc h₂).trans ?_
    have h₄ : D*p^(cost a b (k+1)*s) ≤ 3^k*D*p^(cost a b (k+1)*s) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by positivity))
    rw [mul_assoc 2,h₃,pow_succ' 3]
    linarith only [h₁,h₄]

lemma gap_criterion (a b k : ℕ)
    (h : 2*a*(a+b)^k < b*(a+b)^k + 2*a*a^k) :
    2 * cost a b k < extent a b k := by
  have he : 2*a*(a+b)^k = 2*cost a b k + 2*a*a^k := by
    rw [cost,← saving_add a b k]
    ring
  unfold extent
  omega

/-- A residue exponent strictly larger than one half still suffices
for power saving at every fixed representation cap. -/
theorem critical_gap (k : ℕ) :
    2 * cost (3^k+1) (2*3^k) k < extent (3^k+1) (2*3^k) k := by
  let a := 3^k+1
  let b := 2*3^k
  apply gap_criterion a b k
  have ht : a+b ≤ 3*a := by unfold a b; omega
  have hu : (a+b)^k < a*a^k := by
    apply (Nat.pow_le_pow_left ht k).trans_lt
    rw [mul_pow]
    exact Nat.mul_lt_mul_of_pos_right (by unfold a; omega) (by unfold a; positivity)
  have he : 2*a = b+2 := by unfold a b; omega
  rw [he,add_mul]
  linarith only [hu,congrArg (· * a^k) he]

end Erdos749.Projection
