import Erdos749.ProjectionDensity

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Projection

variable {F G : Finset ℕ} {p q a b k s D T : ℕ}

/-!
Iterate the exponent saving whenever the whole modular footprint has
cardinality comparable to the true prefix. No regular language or
independence between digits is assumed.
-/

variable {A : Set ℕ} {C : ℝ} {D₀ u : ℕ}

def Comparable (A : Set ℕ) (p D₀ : ℕ) :=
  ∀ j : ℕ, (classes A (p^j)).card ≤ D₀ * (box A (p^j)).card

lemma base_bound (A : Set ℕ) (p : ℕ) : Small A p 1 1 1 := by
  intro j
  simp only [one_mul]
  exact (card_le_card (filter_subset _ _)).trans_eq (card_range _)

lemma advance (hp : 0 < p) (hD : 0 < D)
    (hc : GlobalCap A C) (hC : C < (2:ℝ)^(k+1)) (h : Comparable A p D₀)
    (hm : Small A p a b D) : Small A p (cost a b k) (extent a b k) (D₀*(3^k*D)) := by
  intro j
  have ht := finite_projection hp hD (box_range A (p^(extent a b k*j)))
    (cap_boxes hc hC _) (fun t => (class_limit A (pow_pos hp (b*t)) _).trans (hm t))
  rw [mul_assoc D₀]
  exact (h _).trans (Nat.mul_le_mul_left _ ht)

def contraction (u k : ℕ) : ℝ := 1-1/((u:ℝ)+1)^k

lemma con_bounds (u k : ℕ) : 0 ≤ contraction u k ∧ contraction u k < 1 := by
  have he : (1:ℝ) ≤ ((u:ℝ)+1)^k := one_le_pow₀ (by simp)
  have hp := zero_lt_one.trans_le he
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr (by simpa)),sub_lt_self _ (by positivity)⟩

lemma ratio_drop (hb : 0 < b) (hu : b < a*u) (k : ℕ) :
    (cost a b k:ℝ)/extent a b k ≤ (a:ℝ)/b * contraction u k := by
  have hh : a+b ≤ (u+1)*a := by rw [add_mul,mul_comm u]; omega
  have hf := Nat.pow_le_pow_left hh k
  rw [mul_pow] at hf
  have hsz := saving_add a b k
  have he : (a+b)^k + saving a b k*(u+1)^k ≤ (a+b)^k*(u+1)^k := by
    calc
      _ ≤ (u+1)^k*a^k + saving a b k*(u+1)^k := Nat.add_le_add_right hf _
      _ = _ := by rw [← hsz]; ring
  have hr : ((a:ℝ)+b)^k + (saving a b k:ℝ)*(u+1:ℝ)^k ≤ ((a:ℝ)+b)^k*(u+1:ℝ)^k := by
    exact_mod_cast he
  rw [cost,extent,contraction]
  push_cast
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) a)]

/-- The arithmetic of iterating the drop is common to residue classes
and arbitrary sequences of pruned translates. -/
structure Improves (P : ℕ → ℕ → ℕ → Prop) (k : ℕ) : Prop where
  start : ∃ D, 0 < D ∧ P 1 1 D
  step : ∀ {a b D}, 0 < b → 0 < D → P a b D → ∃ E, 0 < E ∧ P (cost a b k) (extent a b k) E

variable {P : ℕ → ℕ → ℕ → Prop}

lemma iterate (h : Improves P k) (u n : ℕ) :
    ∃ a b D : ℕ, 0 < b ∧ 0 < D ∧ P a b D ∧
        (a*u ≤ b ∨ (a:ℝ)/b ≤ contraction u k ^ n) := by
  induction n with
  | zero =>
    obtain ⟨D,hD,hm⟩ := h.start
    exact ⟨1,1,D,by decide,hD,hm,Or.inr (by simp)⟩
  | succ n ih =>
    obtain ⟨a,b,D,hb,hD,hm,hu⟩ := ih
    by_cases ht : a*u ≤ b
    · exact ⟨a,b,D,hb,hD,hm,Or.inl ht⟩
    obtain ⟨E,hE,he⟩ := h.step hb hD hm
    refine ⟨cost a b k,extent a b k,E,by unfold extent; positivity,hE,he,Or.inr ?_⟩
    rw [pow_succ]
    exact (ratio_drop hb (not_le.mp ht) k).trans
      (mul_le_mul_of_nonneg_right (hu.resolve_left ht) (con_bounds _ _).1)

lemma Improves.any (h : Improves P k) (hu : 0 < u) :
    ∃ a b D : ℕ, 0 < b ∧ 0 < D ∧ P a b D ∧ a*u ≤ b := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (show 0 < 1/(u:ℝ) by positivity) (con_bounds u k).2
  obtain ⟨a,b,D,hb,hD,hm,ht⟩ := iterate h u n
  refine ⟨a,b,D,hb,hD,hm,ht.elim id fun he => ?_⟩
  have he' := (div_lt_div_iff₀ (by positivity : 0 < (b:ℝ)) (by positivity :
    0 < (u:ℝ))).mp (he.trans_lt hn)
  rw [one_mul] at he'
  exact_mod_cast he'.le

theorem any_power (hp : 0 < p) (hD₀ : 0 < D₀) (hc : GlobalCap A C)
    (hC : C < (2:ℝ)^(k+1)) (h : Comparable A p D₀) (hu : 0 < u) :
    ∃ a b D : ℕ, 0 < b ∧ 0 < D ∧ Small A p a b D ∧ a*u ≤ b := by
  refine Improves.any (k := k) ⟨⟨1,by decide,base_bound _ _⟩,?_⟩ hu
  intro a b D _ hD hm
  exact ⟨_,by positivity,advance hp hD hc hC h hm⟩

end Erdos749.Projection
