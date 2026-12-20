import Erdos749.TaggedPins

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

variable (s : Scheme) {k l N : ℕ}

def hits (w : s.Table) (k l : ℕ) :=
  (tuples (s.links k l) (s.g+1)).filter fun F =>
    s.Clean F ∧ ∀ j : Fin s.g, F j.succ ∈ s.fibre w (F 0)

def marks (w : s.Table) (d : s.Assignment) (k l : ℕ) :=
  ((s.hits w k l).filter fun F => ∀ j, s.Paired d (F j)).image fun F => (F 0).1.1

abbrev Options (N : ℕ) := s.Draw N × s.Schedule N

lemma hit_bound (w : s.Table) (k l : ℕ) :
    (s.hits w k l).card ≤ ∑ u ∈ s.links k l, (s.fibre w u).card^s.g := by
  have he : ∀ F ∈ s.hits w k l, F 0 ∈ s.links k l :=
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

lemma hit_total (hl : l ≤ k) (hN : k ≤ N) (h : s.Active k l) :
    (∑ w : s.Draw N, (s.hits (s.extend w) k l).card) ≤
      (2^(s.e*(k+l))*s.T^(k+l)) * (s.cost^s.g * Fintype.card (s.Draw N)) := by
  apply le_trans (sum_le_sum (s := univ) fun w _ => s.hit_bound (s.extend w) k l)
  rw [sum_comm]
  apply le_trans (sum_le_sum (fun u hu => s.fibre_moment hl hN h hu le_rfl))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (s.links_bound k l)

lemma mark_count (w : s.Table) (hl : l < k) (hN : k ≤ N) :
    (∑ d : s.Schedule N, (s.marks w (s.fill d) k l).card) * s.T^((k+l)*(s.g+1)) ≤
      (s.hits w k l).card * Fintype.card (s.Schedule N) := by
  let F (d : s.Schedule N) := (s.hits w k l).filter fun f => ∀ j, s.Paired (s.fill d) (f j)
  let G (f : s.Batch k l) :=
    (univ : Finset (s.Schedule N)).filter fun d => ∀ j, s.Paired (s.fill d) (f j)
  have he := flip_sum univ (s.hits w k l) F G (fun _ _ => filter_subset _ _)
    (fun _ _ => subset_univ _) (fun _ _ f hf => by simp [F,G,hf]) (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at he
  have hh : (∑ d : s.Schedule N, (s.marks w (s.fill d) k l).card) ≤
      ∑ d : s.Schedule N, (F d).card := sum_le_sum fun _ _ => card_image_le
  apply le_trans (Nat.mul_le_mul_right _ hh)
  rw [he,Finset.sum_mul]
  conv_rhs => rw [← smul_eq_mul,← sum_const]
  refine sum_le_sum fun f hf => s.batch_cost hl hN (mem_filter.mp hf).2.1 ?_
  exact tuples_mem.mp (mem_filter.mp hf).1

lemma mark_total (hl : l < k) (hN : k ≤ N) (h : s.Active k l) :
    (∑ a : s.Options N, (s.marks (s.extend a.1) (s.fill a.2) k l).card) *
      s.T^((k+l)*s.g) ≤
        2^(s.e*(k+l)) * s.cost^s.g * Fintype.card (s.Options N) := by
  apply le_of_mul_le_mul_right _ (pow_pos s.T_pos (k+l))
  rw [mul_assoc,← pow_add,← Nat.mul_succ,Fintype.sum_prod_type,Finset.sum_mul]
  apply le_trans (sum_le_sum (fun w _ => s.mark_count (s.extend w) hl hN))
  rw [← Finset.sum_mul,Fintype.card_prod]
  exact (Nat.mul_le_mul_right _ (s.hit_total hl.le hN h)).trans (le_of_eq (by ring))

end Erdos749.Tagged.Scheme
