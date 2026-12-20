import Erdos749.MomentLP

/-! A finite independent product draw with arbitrary probabilities. -/

open Finset
noncomputable section
namespace Erdos749.Moment

structure Coin where
  p : ℕ → ℝ
  pos : ∀ i, 0 ≤ p i
  bound : ∀ i, p i ≤ 1

namespace Coin

variable (b : Coin) (S : Finset ℕ)

def wt (F : Finset ℕ) := (∏ i ∈ F, b.p i) * ∏ i ∈ S \ F, (1-b.p i)

lemma wt_pos (F : Finset ℕ) : 0 ≤ b.wt S F :=
  mul_nonneg (prod_nonneg fun i _ => b.pos i) (prod_nonneg fun i _ => sub_nonneg.mpr (b.bound i))

lemma wt_sum : ∑ F ∈ S.powerset, b.wt S F = 1 := by
  unfold wt
  rw [← prod_add]
  simp

def E (f : Finset ℕ → ℝ) := ∑ F ∈ S.powerset, b.wt S F * f F

lemma const (c : ℝ) : b.E S (fun _ => c) = c := by rw [E, ← sum_mul, wt_sum, one_mul]

lemma mono {f g : Finset ℕ → ℝ} (h : ∀ F, f F ≤ g F) : b.E S f ≤ b.E S g :=
  sum_le_sum fun F _ => mul_le_mul_of_nonneg_left (h F) (b.wt_pos _ _)

lemma choose (f : Finset ℕ → ℝ) : ∃ F ⊆ S, f F ≤ b.E S f := by
  by_contra! h
  have he : ∃ F ∈ S.powerset, 0 < b.wt S F := by
    by_contra! hn
    have := sum_nonpos hn
    rw [wt_sum] at this
    norm_num at this
  have hi : b.E S (fun _ => b.E S f) < b.E S f := by
    apply sum_lt_sum
    · exact fun F hF => mul_le_mul_of_nonneg_left (h F (mem_powerset.mp hF)).le (b.wt_pos _ F)
    obtain ⟨F,hF,hp⟩ := he
    exact ⟨F,hF,mul_lt_mul_of_pos_left (h F (mem_powerset.mp hF)) hp⟩
  rw [const] at hi
  exact lt_irrefl _ hi

lemma scale (c : ℝ) (f : Finset ℕ → ℝ) : b.E S (fun F => c * f F) = c * b.E S f := by
  rw [E, E, Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma add (f g : Finset ℕ → ℝ) : b.E S (fun F => f F + g F) = b.E S f + b.E S g := by
  simp only [E, mul_add, sum_add_distrib]

lemma sum {ι : Type} (s : Finset ι) (f : ι → Finset ℕ → ℝ) :
    b.E S (fun F => ∑ i ∈ s, f i F) = ∑ i ∈ s, b.E S (f i) := by
  simp only [E, Finset.mul_sum]
  rw [sum_comm]

lemma step {x : ℕ} (hx : x ∉ S) (f : Finset ℕ → ℝ) :
    b.E (insert x S) f =
      (1-b.p x) * b.E S f + b.p x * b.E S (fun F => f (insert x F)) := by
  rw [E, sum_powerset_insert hx, E, E, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine sum_congr rfl fun F hF => ?_
    have hn : x ∉ F := fun h => hx (mem_powerset.mp hF h)
    have h : insert x S \ F = insert x (S \ F) := by ext a; simp; grind
    rw [wt, wt, h, prod_insert (by simp [hx])]
    ring
  · refine sum_congr rfl fun F hF => ?_
    have hn : x ∉ F := fun h => hx (mem_powerset.mp hF h)
    have h : insert x S \ insert x F = S \ F := by ext a; simp; grind
    rw [wt, wt, h, prod_insert hn]
    ring

variable {S}

lemma factor {x : ℕ} (hx : x ∈ S) (f : Finset ℕ → ℝ)
    (hf : ∀ F, f (insert x F) = f F) :
    b.E S (fun F => if x ∈ F then f F else 0) = b.p x * b.E S f := by
  have hs : insert x (S.erase x) = S := insert_erase hx
  rw [← hs, step _ _ (notMem_erase _ _), step _ _ (notMem_erase _ _) f]
  have he : b.E (S.erase x) (fun F => if x ∈ F then f F else 0) = 0 := by
    exact sum_eq_zero fun F hF => by
      have hn : x ∉ F := fun h => notMem_erase _ _ (mem_powerset.mp hF h)
      simp [hn]
  simp only [mem_insert_self, ite_true, hf, he]
  ring

lemma pair {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y)
    (f : Finset ℕ → ℝ) (hf : ∀ F, f (insert x F) = f F) (hg : ∀ F, f (insert y F) = f F) :
    b.E S (fun F => if x ∈ F ∧ y ∈ F then f F else 0) = b.p x * b.p y * b.E S f := by
  rw [mul_assoc, ← factor b hy f hg, ← factor b hx _ (by
    intro F
    simp [hxy.symm,hf])]
  simp only [ite_and]

end Coin
end Erdos749.Moment
