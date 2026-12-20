import Erdos749.ExposureTilt
import Mathlib.LinearAlgebra.Lagrange

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! On each side of the mean, interpolate a low-degree test at d+1
strictly positive channel parameters. -/

open Polynomial

def node (e : ℝ) {d : ℕ} (i : Fin (d+1)) :=
  e*((i.val:ℝ)+1)/(8*((d:ℝ)+1))

structure Width (e : ℝ) : Prop where
  pos : 0 < e
  small : e ≤ 1

variable {e : ℝ} {d : ℕ}

lemma node_pos (h : Width e) (i : Fin (d+1)) : 0 < node e i := by
  have := h.pos
  unfold node
  positivity

lemma node_lt (h : Width e) (i : Fin (d+1)) : 4*node e i < e := by
  have he := h.pos
  have hi : (i.val:ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold node
  field_simp
  nlinarith only [hi,Nat.cast_nonneg (α := ℝ) d,he,mul_le_mul_of_nonneg_right hi he.le]

lemma node_one (h : Width e) (i : Fin (d+1)) : node e i < 1 := by
  linarith only [node_lt h i,h.small]

lemma node_good (h : Width e) (i : Fin (d+1)) : node e i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨(node_pos h i).le,(node_one h i).le⟩

lemma node_inj (h : Width e) : Function.Injective (node e (d := d)) := by
  intro i j he
  have hh := h.pos
  unfold node at he
  field_simp at he
  exact Fin.ext (by exact_mod_cast (show (i.val:ℝ) = j.val by linarith))

def weight (e : ℝ) {d : ℕ} (i : Fin (d+1)) : ℝ :=
  (Lagrange.basis univ (node e) i).eval 0

lemma interpolate (h : Width e) (p : ℝ[X]) (hp : p.natDegree ≤ d) :
    p.eval 0 = ∑ i : Fin (d+1), weight e i * p.eval (node e i) := by
  have hd : p.degree < ↑((univ : Finset (Fin (d+1))).card) := by
    refine degree_le_natDegree.trans_lt ?_
    rw [card_univ,Fintype.card_fin]
    exact_mod_cast Nat.lt_succ_of_le hp
  conv_lhs => rw [Lagrange.eq_interpolate (node_inj h).injOn hd,Lagrange.interpolate_apply]
  rw [eval_finsetSum]
  exact sum_congr rfl fun _ _ => by rw [eval_mul,eval_C,mul_comm]; rfl

def ray (hi : Bool) (p : ℝ) (x : Bool) : ℝ[X] :=
  if hi then (if x then 1-X*C (1-p) else 0) else (if x then 1 else X*C p)

lemma ray_val (hi : Bool) (p t : ℝ) (x : Bool) :
    (ray hi p x).eval t = turn hi p t x := by
  cases hi <;> cases x <;> simp [ray,turn]; ring

lemma ray_deg (hi : Bool) (p : ℝ) (x : Bool) :
    (ray hi p x).natDegree ≤ 1 := by
  cases hi <;> cases x <;> simp [ray] <;> compute_degree!

lemma query_interp (hi : Bool) (h : Width e) (b : Coin) (F : Bits)
    {A S : Bits} (hs : A ⊆ S) (hd : A.card ≤ d) :
    query A F = ∑ i : Fin (d+1), weight e i *
      (channel hi b (node e i) (node_good h i) F).E S (query A) := by
  let f := fun j => ray hi (b.p j) (decide (j ∈ F))
  have he : (∏ j ∈ A, f j).natDegree ≤ d := by
    refine (natDegree_prod_le A f).trans ?_
    simpa using (sum_le_sum (s := A) fun i _ =>
      ray_deg hi (b.p i) (decide (i ∈ F))).trans (by simpa using hd : (∑ _ ∈ A, 1) ≤ d)
  rw [← show (∏ j ∈ A, f j).eval 0 = query A F by
    rw [eval_prod]
    by_cases hA : A ⊆ F
    · rw [query,ite_eq_left hA]
      exact prod_eq_one fun j hj => by cases hi <;> simp [f,ray,hA hj]
    · rw [query,ite_eq_right hA]
      obtain ⟨j,hj,hf⟩ := not_subset.mp hA
      exact prod_eq_zero hj (by cases hi <;> simp [f,ray,hf]),interpolate h _ he]
  refine sum_congr rfl fun i _ => ?_
  unfold query
  rw [Coin.on_prob _ hs,eval_prod]
  simp only [f,ray_val,channel]

end Erdos749.Moment.Exposure
