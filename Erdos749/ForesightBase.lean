import Erdos749.HarborQuotaLimit

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Foresight
open Trellis Harbor

open scoped BigOperators
variable {α : ℕ → Type} {i j m n : ℕ} {b : ℝ} {Ω : Type} [Fintype Ω]

abbrev Context (n : ℕ) := Word n × Word n
abbrev Cost (α : ℕ → Type) := ∀ i n, α i → Context n → ℕ
abbrev State (α : ℕ → Type) := ∀ i, α i
abbrev Rule (α : ℕ → Type) := ∀ i, State α → α i → Prop

def total (C : Cost α) (F : State α) (i n : ℕ) (u : Context n) :=
  ∑ j ∈ range i, C j n (F j) u

def bill (C : Cost α) (b : ℝ) (F : State α) (i n : ℕ) (u : Context n) :=
  exp (√(n:ℝ) * (total C F i n u) / b - 10*n)

def energy (C : Cost α) (b : ℝ) (F : State α) (i : ℕ) :=
  ∑ n ∈ range (i^2), ∑ u, bill C b F i n u

def step (C : Cost α) (b : ℝ) (F : State α) (i : ℕ) (x : α i) :=
  ∑ n ∈ range ((i+1)^2), ∑ u,
    bill C b F i n u * exp (√(n:ℝ) * (C i n x u) / b)

def Delayed (C : Cost α) := ∀ i n, i^2 < n → ∀ x u, C i n x u = 0

def LightStep (C : Cost α) (b : ℝ) (i : ℕ) (X : Ω → α i) :=
  ∀ (n : ℕ) u, (𝔼 w, exp (√(n:ℝ) * (C i n (X w) u) / b)) ≤ 3

def Obtainable (C : Cost α) (b : ℝ) (i : ℕ) (P : α i → Prop) : Prop :=
  ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (X : Ω → α i),
    Safe (fun w => P (X w)) (3/4) ∧ LightStep C b i X

variable {C : Cost α} {F G : State α}

lemma total_eq (h : ∀ j < i, F j = G j) (u : Context n) :
    total C F i n u = total C G i n u :=
  sum_congr rfl fun j hj => by rw [h _ (mem_range.mp hj)]

lemma step_eq (h : ∀ j < i, F j = G j) (x : α i) :
    step C b F i x = step C b G i x := by
  simp only [step,bill,total_eq h]

lemma advance (F : State α) (i : ℕ) :
    energy C b F (i+1) = step C b F i (F i) := by
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro u _
  rw [bill,bill,total,total,sum_range_succ,Nat.cast_add,← exp_add]
  exact congrArg exp (by ring)

lemma step_nonneg (C : Cost α) (b : ℝ) (F : State α) (x : α i) :
    0 ≤ step C b F i x := by
  unfold step bill
  exact sum_nonneg (fun _ _ => sum_nonneg fun _ _ => by positivity)

lemma outside (h : Delayed C) (hi : i^2 ≤ n) (F : State α) (u : Context n) :
    total C F i n u = 0 := by
  apply sum_eq_zero
  intro j hj
  have hh := mem_range.mp hj
  exact h j n ((Nat.pow_lt_pow_left hh (by decide : 2 ≠ 0)).trans_le hi) _ _

end Erdos749.Foresight
