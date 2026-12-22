import Erdos749.ReedBudget

/-! Simultaneous flat and graph control, with an additional test for coverage. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Draw
open Real

variable {V : Type*} {T : Finset V} {d m k n : ℕ} {p t L : ℝ}

/-- The triplet test has a separate tilt: there are few disjoint forks even
when a typical matching is large. -/
structure Rates (P d n : ℕ) (p t L : ℝ) (m k : ℕ) : Prop where
  pos : 0 ≤ p
  prob : p ≤ 1
  tilt : 0 < t
  single : L + (exp 1 - 1) * (n * p) ≤ m
  edge : L + (exp 1 - 1) * (↑(P * d) * p ^ 2) ≤ m
  fork : L + (exp t - 1) * (↑(P * (d*d)) * p ^ 3) ≤ t * k

structure Fair (T : Finset V) (d : ℕ) (G : Net V) : Prop where
  inside : ∀ a ∈ G, a ⊆ T
  two : ∀ a ∈ G, #a = 2
  sparse : ∀ x ∈ T, #(atPoint G x) ≤ d

theorem sieve (R : Rates #T d n p t L m k)
    {A : Net V} (ha : ∀ X ∈ A, X ⊆ T ∧ #X ≤ n)
    {B : Finset (Net V)} (hb : ∀ G ∈ B, Fair T d G)
    {cost : Finset V → ℝ} (hc : ∀ S ⊆ T, 0 ≤ cost S)
    (budget : #A * exp (-L) + #B * (2 * exp (-L)) +
      (uniform T R.pos R.prob).avg cost < 1) :
    ∃ S ⊆ T, cost S < 1 ∧
      (∀ X ∈ A, #(S ∩ X) ≤ m) ∧ (∀ G ∈ B, #(live G S) ≤ m + k * 3 * d) := by
  let D := uniform T R.pos R.prob
  let f (X : Finset V) := D.alone X L
  let g (G : Net V) := D.bill G t L
  have hf : D.avg (pay A f) ≤ #A * exp (-L) :=
    D.pay_avg fun X hx => D.alone_avg (ha X hx).1 L
  have hg : D.avg (pay B g) ≤ #B * (2 * exp (-L)) :=
    D.pay_avg fun G hx => D.bill_avg (hb G hx).inside R.tilt.le L
  obtain ⟨S,hS,he⟩ := D.draw fun W => pay A f W + pay B g W + cost W
  rw [add,add] at he
  have hi := lt_of_le_of_lt (he.trans (add_le_add_left (add_le_add hf hg) _)) budget
  have hu : ∀ X ∈ A, 0 ≤ f X S := fun X _ => D.alone_pos X _ _
  have hv : ∀ G ∈ B, 0 ≤ g G S := fun G _ => D.bill_pos G R.tilt.le _ _
  have hp := pay_nonneg _ _ _ hu
  have hq := pay_nonneg _ _ _ hv
  have hw := hc _ hS
  refine ⟨S,hS,by linarith,?_,?_⟩
  · intro X hx
    have hm : f X S < 1 := by linarith [pay_one hu hx]
    exact alone_cap R.pos R.prob (ha X hx).2 R.single hm
  · intro G hx
    have hm : g G S < 1 := by linarith [pay_one hv hx]
    have h := hb G hx
    exact bill_cap R.pos R.prob R.tilt h.inside h.two h.sparse R.edge R.fork hm

/-- Missing tests only need a matching in the prescribed graph, not in the sample. -/
structure Demand (T : Finset V) (r : ℕ) (G : Net V) : Prop where
  source : ∃ J ∈ lists G id, (∀ a ∈ J, a ⊆ T ∧ #a = 2) ∧ r ≤ #J

lemma Demand.loss {r : ℕ} {G : Net V} (h : Demand T r G) (hp : 0 ≤ p) (hq : p ≤ 1) :
    (uniform T hp hq).avg (missed G id) ≤ exp (-(r * p ^ 2)) := by
  obtain ⟨J,hJ,hj,hr⟩ := h.source
  obtain ⟨hs,hd⟩ := (mem_lists _ _).mp hJ
  let D := uniform T hp hq
  have hk : D.avg (missed G id) ≤ D.avg (missed J id) := by
    refine D.mono fun S _ => ?_
    unfold missed
    split
    · split <;> norm_num
    · next hn =>
      have : ¬∃ i ∈ J, id i ⊆ S := by
        rintro ⟨i,hi,hh⟩
        exact hn ⟨i,hs hi,hh⟩
      simp only [this, ite_false,le_refl]
  refine hk.trans ((D.miss J id hd fun _ hi => (hj _ hi).1).trans ?_)
  rw [exp_le_exp,neg_le_neg_iff,show D = uniform T hp hq from rfl,
    uniform_mass _ _ _ (U:=id) (r:=2) fun _ hi => (hj _ hi).2]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (sq_nonneg _)

end Draw

end Erdos749.Reed
