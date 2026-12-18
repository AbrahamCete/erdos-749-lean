import Erdos749.Marginals

open Finset Real Filter Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Width.Blocks

variable {F G : Finset ℕ} {q t i : ℕ}

/-!
Two distinct top digits reduce an ordered representation budget by a
factor of two on the intersection of their sections. Keeping the common
low digits intact makes this true for ordinary integer addition.
-/

def slice (G : Finset ℕ) (Q a : ℕ) := (range Q).filter fun x => x+Q*a ∈ G

lemma in_slice {Q x a : ℕ} : x ∈ slice G Q a ↔ x < Q ∧ x+Q*a ∈ G := by
  simp [slice]

def branch (Q a b : ℕ) (z : ℕ × Pair) : Pair :=
  (z.2.1 + Q*(if z.1 = 0 then a else b), z.2.2 + Q*(if z.1 = 0 then b else a))

theorem double_ways {Q a b : ℕ} (hQ : 0 < Q) (h : a ≠ b) (G : Finset ℕ) (n : ℕ) :
    2 * ways (slice G Q a ∩ slice G Q b) (slice G Q a ∩ slice G Q b) n ≤
      ways G G (n+Q*a+Q*b) := by
  let H := slice G Q a ∩ slice G Q b
  have side {z : ℕ × Pair} (hz : z ∈ range 2 ×ˢ solutions H H n) :
      z.1 < 2 ∧ z.2.1 < Q ∧ z.2.2 < Q := by
    obtain ⟨hl,hr⟩ := mem_product.mp hz
    obtain ⟨⟨h₁,h₂⟩,_⟩ := mem_solutions.mp hr
    exact ⟨mem_range.mp hl,(in_slice.mp (mem_inter.mp h₁).1).1,
      (in_slice.mp (mem_inter.mp h₂).1).1⟩
  change 2 * (solutions H H n).card ≤ _
  rw [← card_range 2, ← card_product]
  refine card_le_card_of_injOn (branch Q a b) ?_ ?_
  · intro z hz
    obtain ⟨⟨h₁,h₂⟩,he⟩ := mem_solutions.mp (mem_product.mp hz).2
    simp only [H,mem_inter,in_slice] at h₁ h₂
    apply mem_solutions.mpr
    by_cases hn : z.1 = 0
    · simp only [branch,hn,ite_true]
      exact ⟨⟨h₁.1.2,h₂.2.2⟩,by omega⟩
    · simp only [branch,hn,ite_false]
      exact ⟨⟨h₁.2.2,h₂.1.2⟩,by omega⟩
  · intro z hz w hw he
    obtain ⟨h₁,h₂,_⟩ := side hz
    obtain ⟨h₃,h₄,_⟩ := side hw
    simp only [branch,Prod.mk.injEq] at he
    have hc := congrArg (· / Q) he.1
    simp only [Nat.add_mul_div_left _ _ hQ,Nat.div_eq_of_lt h₂,Nat.div_eq_of_lt h₄,
      zero_add] at hc
    have heq : z.1 = w.1 := by split_ifs at hc <;> omega
    rw [heq] at he
    exact Prod.ext heq (Prod.ext (Nat.add_right_cancel he.1) (Nat.add_right_cancel he.2))

def gate (G : Finset ℕ) (Q x a : ℕ) : ℝ := if x+Q*a ∈ G then 1 else 0
def sectionMass (F G : Finset ℕ) (q t x : ℕ) : ℝ :=
  ∑ a ∈ range q, law F q t a * gate G (q^t) x a

lemma mass_range (hg : G ⊆ range (q^t)) (F : Finset ℕ) :
    mass F q t G = ∑ x ∈ range (q^t), if x ∈ G then weight F q t x else 0 := by
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hg]
  rfl

lemma mass_sections (hq : 0 < q) (hg : G ⊆ range (q^(t+1))) (F : Finset ℕ) :
    mass F q (t+1) G = ∑ x ∈ range (q^t), weight F q t x * sectionMass F G q t x := by
  rw [mass_range hg,split_range hq]
  refine sum_congr rfl fun x hx => ?_
  rw [sectionMass,Finset.mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [w_next hq (mem_range.mp hx) (mem_range.mp ha), gate]
  split <;> simp

lemma mass_two (G F : Finset ℕ) (q t a b : ℕ) :
    mass F q t (slice G (q^t) a ∩ slice G (q^t) b) =
      ∑ x ∈ range (q^t), weight F q t x * gate G (q^t) x a * gate G (q^t) x b := by
  have hg : slice G (q^t) a ∩ slice G (q^t) b ⊆ range (q^t) := fun _ hx =>
    mem_range.mpr (in_slice.mp (mem_inter.mp hx).1).1
  rw [mass_range hg]
  refine sum_congr rfl fun x hx => ?_
  simp only [mem_inter,in_slice,mem_range.mp hx,true_and,gate]
  split_ifs <;> simp_all

lemma mass_single (G F : Finset ℕ) (q t : ℕ) (hq : 0 < q) (hg : G ⊆ range (q^(t+1))) :
    mass F q (t+1) G = ∑ a ∈ range q, law F q t a *
      mass F q t (slice G (q^t) a ∩ slice G (q^t) a) := by
  rw [mass_sections hq hg]
  simp_rw [sectionMass, mass_two, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun x _ => ?_
  rw [gate]
  split <;> ring

lemma square_mass (h : F.Nonempty) (hq : 0 < q) (hg : G ⊆ range (q^(t+1))) :
    mass F q (t+1) G ^ 2 ≤ ∑ a ∈ range q, ∑ b ∈ range q, law F q t a * law F q t b *
      mass F q t (slice G (q^t) a ∩ slice G (q^t) b) := by
  let f := weight F q t
  let g := sectionMass F G q t
  have ht := sum_sq_le_sum_mul_sum_of_sq_le_mul (range (q^t))
    (r := fun x => f x * g x) (f := f) (g := fun x => f x * (g x)^2)
    (fun x _ => w_nn _ _ _ _) (fun x _ => mul_nonneg (w_nn _ _ _ _) (sq_nonneg _))
    (fun x _ => by exact le_of_eq (by ring))
  rw [show (∑ x ∈ range (q^t), f x) = 1 from mass_total h hq t,one_mul] at ht
  rw [mass_sections hq hg]
  refine ht.trans_eq ?_
  simp_rw [g, sectionMass, sq, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [mass_two,Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by unfold f; ring

end Erdos749.Width.Blocks
