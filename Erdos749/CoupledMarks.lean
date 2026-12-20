import Erdos749.CoupledAssignments

open Finset Real Erdos749.Tagged Erdos749.Tagged.Scheme
open scoped Classical
noncomputable section
namespace Erdos749.Coupled.Plan

variable (P : Plan) {k l N : ℕ}

def hits (w : P.s.Table) (k l : ℕ) :=
  (tuples (P.s.links k l) (P.s.g+1)).filter fun F =>
    P.Separated F ∧ ∀ j : Fin P.s.g, F j.succ ∈ P.s.fibre w (F 0)

def marks (w : P.s.Table) (d : P.Assignment) (k l : ℕ) :=
  ((P.hits w k l).filter fun F => P.Compatible d F).image fun F => (F 0).1

lemma hit_bound (w : P.s.Table) (k l : ℕ) :
    (P.hits w k l).card ≤ ∑ u ∈ P.s.links k l, (P.s.fibre w u).card^P.s.g := by
  have he : ∀ F ∈ P.hits w k l, F 0 ∈ P.s.links k l :=
    fun _ hf => tuples_mem.mp (mem_filter.mp hf).1 _
  rw [card_eq_sum_card_fiberwise (f := fun F => F 0) (fun _ h => he _ h)]
  refine sum_le_sum fun u _ => ?_
  rw [← tuples_card]
  apply card_le_card_of_injOn (fun F j => F j.succ)
  · intro F hF
    obtain ⟨hf,hu⟩ := mem_filter.mp hF
    rw [← hu]
    exact tuples_mem.mpr (mem_filter.mp hf).2.2
  · intro F hF G hG he
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · exact (mem_filter.mp hF).2.trans (mem_filter.mp hG).2.symm
    · exact congrFun he i

lemma hit_total (hl : l ≤ k) (hN : k ≤ N) (h : P.s.Active k l) :
    (∑ w : P.s.Draw N, (P.hits (P.s.extend w) k l).card) ≤
      (2^(P.s.e*(k+l))*P.s.T^(k+l)) * (P.s.cost^P.s.g * Fintype.card (P.s.Draw N)) := by
  apply le_trans (sum_le_sum (s := univ) fun w _ => P.hit_bound (P.s.extend w) k l)
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun u hu => P.s.fibre_moment hl hN h hu le_rfl))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (P.s.links_bound k l)

lemma mark_count (w : P.s.Table) (hl : l < k) (hN : k ≤ N) :
    (∑ d : P.Schedule N, (P.marks w (P.fill d) k l).card) * P.u.D^(P.pinsLength k l) ≤
      (P.hits w k l).card * (2^(P.u.e*P.pinsLength k l) * Fintype.card (P.Schedule N)) := by
  let F (d : P.Schedule N) := (P.hits w k l).filter fun f => P.Compatible (P.fill d) f
  let G (f : P.s.Batch k l) :=
    (univ : Finset (P.Schedule N)).filter fun d => P.Compatible (P.fill d) f
  have he := flip_sum univ (P.hits w k l) F G (fun _ _ => filter_subset _ _)
    (fun _ _ => subset_univ _) (fun _ _ f hf => by simp [F,G,hf]) (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at he
  have hh : (∑ d : P.Schedule N, (P.marks w (P.fill d) k l).card) ≤
      ∑ d : P.Schedule N, (F d).card := sum_le_sum fun _ _ => card_image_le
  apply le_trans (Nat.mul_le_mul_right _ hh)
  rw [he,Finset.sum_mul]
  conv_rhs => rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun f hf => P.assignment_cost hl hN (mem_filter.mp hf).2.1 ?_
  exact tuples_mem.mp (mem_filter.mp hf).1


lemma mark_total (hl : l < k) (hN : k ≤ N) (h : P.s.Active k l) :
    (∑ a : P.Options N, (P.marks (P.s.extend a.1) (P.fill a.2) k l).card) *
      P.u.D^(P.pinsLength k l) ≤
        (2^(P.s.e*(k+l))*P.s.T^(k+l)) * P.s.cost^P.s.g * 2^(P.u.e*P.pinsLength k l) *
          Fintype.card (P.Options N) := by
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply le_trans (sum_le_sum (fun w _ => P.mark_count (P.s.extend w) hl hN))
  rw [← Finset.sum_mul,Fintype.card_prod]
  exact (Nat.mul_le_mul_right _ (P.hit_total hl.le hN h)).trans (le_of_eq (by ring))

lemma mark_budget (hk : P.start ≤ k) (hl : l < k) (hN : k ≤ N) (h : P.s.Active k l) :
    (∑ a : P.Options N, (P.marks (P.s.extend a.1) (P.fill a.2) k l).card) *
      2^(3*k) ≤ Fintype.card (P.Options N)*P.keep k := by
  apply le_of_mul_le_mul_right _ (pow_pos P.u.D_pos (P.pinsLength k l))
  rw [mul_right_comm]
  apply le_trans (Nat.mul_le_mul_right _ (P.mark_total hl hN h))
  rw [mul_right_comm,mul_comm _ (Fintype.card _),mul_assoc (Fintype.card _)]
  exact Nat.mul_le_mul_left _ (P.pay hk hl h)

def eraseList (w : P.s.Table) (d : P.Assignment) (k : ℕ) :=
  ((range k).filter (P.s.Active k)).biUnion fun l => P.marks w d k l

lemma main_budget (hk : P.start ≤ k) (hN : k ≤ N) :
    (∑ a : P.Options N, (P.eraseList (P.s.extend a.1) (P.fill a.2) k).card) *
      2^(2*k) ≤ Fintype.card (P.Options N)*P.keep k := by
  let L := (range k).filter (P.s.Active k)
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^k)
  rw [mul_assoc,← pow_add,show 2*k+k = 3*k by omega]
  have he (a : P.Options N) : (P.eraseList (P.s.extend a.1) (P.fill a.2) k).card ≤
      ∑ l ∈ L, (P.marks (P.s.extend a.1) (P.fill a.2) k l).card := card_biUnion_le
  apply le_trans (Nat.mul_le_mul_right _ (sum_le_sum (fun a _ => he a)))
  rw [sum_comm,Finset.sum_mul]
  apply le_trans (sum_le_sum (fun l hl =>
    P.mark_budget hk (mem_range.mp (mem_filter.mp hl).1) hN (mem_filter.mp hl).2))
  rw [sum_const,smul_eq_mul,mul_comm]
  exact Nat.mul_le_mul_left _ ((card_filter_le _ _).trans (by rw [card_range]; exact
    Nat.lt_two_pow_self.le))

end Erdos749.Coupled.Plan
