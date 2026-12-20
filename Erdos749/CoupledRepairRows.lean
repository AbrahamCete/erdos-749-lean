import Erdos749.CoupledRepairs

open Finset Real Erdos749.Tagged Erdos749.Tagged.Scheme
open scoped Classical
noncomputable section
namespace Erdos749.Coupled.Plan

/-! The auxiliary fibre is tested at the full field size, not merely
at the size of the shorter auxiliary alphabet. -/

variable (P : Plan) {k l N : ℕ} {u v : ℕ × ℕ}

def broken (N k l : ℕ) (u v : ℕ × ℕ) :=
  (univ : Finset (P.s.Draw N)).filter fun w => P.trouble (P.s.extend w) k l u v

lemma broken_count (hN : k ≤ N) (hl : l < k) (hu : u ∈ P.labels k l)
    (hv : v ∈ P.alternatives k l u) :
    (P.broken N k l u v).card * P.s.modulus^(k-l) ≤ Fintype.card (P.s.Draw N) := by
  obtain ⟨i,hi,he⟩ := P.aux_witness hl hu hv
  let a : P.s.Probe l := fun j => if (j:ℕ) = i then 1 else 0
  let U : P.s.Link k l := (P.plain k u.1,P.plain l u.2)
  let V : P.s.Link k l := (P.plain k v.1,P.plain l v.2)
  have ha : P.s.test U V a ≠ 0 := by
    unfold a
    rw [P.s.test_single i hi]
    exact sub_ne_zero.mpr he.symm
  have hd : (univ : Finset (P.s.Noise k l)).card = P.s.modulus^(k-l) := by
    simp [Noise,K,ZMod.card]
  rw [← hd,← card_product,← card_univ]
  apply card_le_card_of_injOn (fun wd => P.s.shift wd.1 a wd.2) (fun _ _ => mem_univ _)
  rintro ⟨w,d⟩ hw ⟨r,c⟩ hr hh
  have ht : P.s.High (P.s.extend w) U V := (mem_filter.mp (mem_product.mp hw).1).2
  have hs : P.s.High (P.s.extend r) U V := (mem_filter.mp (mem_product.mp hr).1).2
  change P.s.shift w a d = P.s.shift r a c at hh
  have he' : d = c := by
    funext j
    have h₁ := P.s.shift_gap (u := U) (v := V) hN w a d j j.property
    have h₂ := P.s.shift_gap (u := U) (v := V) hN r a c j j.property
    rw [hh,ht j j.property,sub_self,zero_add] at h₁
    rw [hs j j.property,sub_self,zero_add] at h₂
    exact mul_right_cancel₀ ha (h₁.symm.trans h₂)
  subst c
  refine Prod.ext ?_ rfl
  change w = r
  funext j n
  exact add_right_cancel (congrFun (congrFun hh j) n)

lemma bad_total (hN : k ≤ N) (hl : l < k) (h : P.u.Active k l) (hu : u ∈ P.labels k l) :
    (∑ w : P.s.Draw N, (P.bad (P.s.extend w) k l u).card) * P.s.modulus^(k-l) ≤
      6*P.u.width k l * Fintype.card (P.s.Draw N) := by
  have he := flip_sum univ (P.alternatives k l u) (fun w : P.s.Draw N => P.bad (P.s.extend w) k l u)
    (P.broken N k l u) (fun _ _ => filter_subset _ _) (fun _ _ => subset_univ _)
    (fun _ _ _ hv => by simp [bad,broken,hv]) (fun _ => 1)
  simp only [sum_const,smul_eq_mul,mul_one] at he
  rw [he,Finset.sum_mul]
  apply le_trans (sum_le_sum (fun _ hv => P.broken_count hN hl hu hv))
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (P.alternatives_card h hu)

lemma repair_total (hN : k ≤ N) (hl : l < k) (h : P.u.Active k l) :
    (∑ w : P.s.Draw N, (P.repairs (P.s.extend w) k l).card) * P.s.modulus^(k-l) ≤
      P.u.P k * P.u.P l * (6*P.u.width k l) * Fintype.card (P.s.Draw N) := by
  have he (w : P.s.Draw N) : (P.repairs (P.s.extend w) k l).card ≤
      ∑ u ∈ P.labels k l, (P.bad (P.s.extend w) k l u).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  apply le_trans (Nat.mul_le_mul_right _ (sum_le_sum (fun w _ => he w)))
  rw [sum_comm,Finset.sum_mul]
  apply le_trans (sum_le_sum (fun _ hu => P.bad_total hN hl h hu))
  rw [sum_const,smul_eq_mul,← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (P.labels_size k l))

end Erdos749.Coupled.Plan
