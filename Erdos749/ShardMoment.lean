import Erdos749.ShardShift

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Shard

namespace Lens

open Erdos749.Tagged.Scheme (flip_sum tuples tuples_card tuples_mem)

variable {p k l N j m T D V : ℕ} [Fact p.Prime] (s : Lens p) {S : Finset Link} {x : Link}

lemma fresh_total (hN : 2*k ≤ N)
    (ht : (S.filter (Aligned l x)).card ≤ T*p^(k-l)) (f : Fin j → Link) :
    (∑ w ∈ s.holds N k l S x f,
      ((s.cluster (extend w) k l S x).filter (s.Free l x f)).card) ≤
      T * (s.holds N k l S x f).card := by
  let B := (S.filter (Aligned l x)).filter (s.Free l x f)
  let F := fun w : Draw p N => (s.cluster (extend w) k l S x).filter (s.Free l x f)
  have he := flip_sum (s.holds N k l S x f) B F (s.also N k l S x f)
    (fun _ _ _ hv => by
      obtain ⟨hv,hh⟩ := mem_filter.mp hv
      obtain ⟨hv,ha,_⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv,ha⟩,hh⟩)
    (fun _ _ => filter_subset _ _)
    (fun w hw v hv => by simp only [F,also,mem_filter,hw,(mem_filter.mp hv).2,
      and_true,true_and]) (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at he
  rw [he]
  apply le_of_mul_le_mul_right _ (pow_pos (Fact.out (p := p.Prime)).pos (k-l))
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _v ∈ B, (s.holds N k l S x f).card :=
      sum_le_sum fun _ hv => s.fresh_count hN (mem_filter.mp hv).2
    _ ≤ (S.filter (Aligned l x)).card * (s.holds N k l S x f).card := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_filter_le _ _)
    _ ≤ _ := (Nat.mul_le_mul_right _ ht).trans (le_of_eq (by ring))

lemma total (hN : 2*k ≤ N) (hs : s.Fits k l S)
    (ht : (S.filter (Aligned l x)).card ≤ T*p^(k-l)) (f : Fin j → Link) (hj : j ≤ m) :
    (∑ w ∈ s.holds N k l S x f, (s.cluster (extend w) k l S x).card) ≤
      (T+p^(p^m)) * (s.holds N k l S x f).card := by
  rw [add_mul]
  conv_lhs =>
    arg 2; ext w
    rw [← card_filter_add_card_filter_not (s.Free l x f)]
  rw [sum_add_distrib]
  apply Nat.add_le_add (s.fresh_total hN ht f)
  rw [mul_comm,← smul_eq_mul,← sum_const]
  have hp := (Fact.out (p := p.Prime)).pos
  exact sum_le_sum fun w _ => (s.dependent_count hs (extend w) x f).trans
    (Nat.pow_le_pow_right hp (Nat.pow_le_pow_right hp hj))

lemma sum_rows (k l) (S : Finset Link) (x : Link) (j : ℕ) (w : Draw p N → ℕ) :
    (∑ r ∈ space p N, (s.cluster (extend r) k l S x).card^j * w r) =
      ∑ f ∈ tuples S j, ∑ r ∈ s.holds N k l S x f, w r := by
  simpa only [tuples_card] using flip_sum (space p N) (tuples S j)
    (fun r : Draw p N => tuples (s.cluster (extend r) k l S x) j) (s.holds N k l S x)
    (fun _ _ _ hf => tuples_mem.mpr fun i => (mem_filter.mp (tuples_mem.mp hf i)).1)
    (fun _ _ => subset_univ _) (fun _ _ _ _ => by simp [holds,tuples_mem]) w

theorem moment (hN : 2*k ≤ N) (hs : s.Fits k l S)
    (ht : (S.filter (Aligned l x)).card ≤ T*p^(k-l)) (hj : j ≤ m) :
    (∑ w ∈ space p N, (s.cluster (extend w) k l S x).card^j) ≤
      (T+p^(p^m))^j * (space p N).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₀ : j ≤ m := by omega
    specialize ih h₀
    simp only [pow_succ]
    rw [s.sum_rows k l S x j (fun r : Draw p N => (s.cluster (extend r) k l S x).card)]
    calc
      _ ≤ ∑ _f ∈ tuples S j, (T+p^(p^m)) * (s.holds N k l S x _f).card :=
        sum_le_sum fun f _ => s.total hN hs ht f h₀
      _ = (T+p^(p^m)) * ∑ r ∈ space p N, (s.cluster (extend r) k l S x).card^j := by
        have he := s.sum_rows k l S x j (fun _ : Draw p N => 1)
        simp only [mul_one,sum_const,smul_eq_mul] at he
        rw [← Finset.mul_sum,he]
      _ ≤ _ := (Nat.mul_le_mul_left _ ih).trans (le_of_eq (by ring))

lemma maximum {S : Finset Link} (hN : 2*k ≤ N) (hs : s.Fits k l S)
    (hk : deadline p D ≤ k) (hc : S.card ≤ 2^(D*(2*k)))
    (ht : ∀ x ∈ S, (S.filter (Aligned l x)).card ≤ 2^(V+4)*p^(k-l)) :
    Risk (space p N) (2^(4*k))
      (fun w => ∀ x ∈ S, (s.cluster (extend w) k l S x).card ≤ 2^(V+3*k)) := by
  apply Risk.all (F := fun x w => (s.cluster (extend w) k l S x).card ≤ 2^(V+3*k))
    (2^(D*(2*k))) (by positivity) hc
  intro x hx
  let f := fun w : Draw p N => (s.cluster (extend w) k l S x).card^(D+4)
  apply Risk.markov (f := f) (T := (2^(V+3*k))^(D+4)) (by positivity)
  · apply le_trans (Nat.mul_le_mul_right _ (s.moment hN hs (ht _ hx) (le_refl (D+4))))
    rw [mul_right_comm]
    apply Nat.mul_le_mul_right
    apply le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (huge hk) _))
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  · intro w _ hw
    exact le_of_not_gt (fun he => (Nat.pow_lt_pow_left he (by omega : D+4 ≠ 0)).not_ge hw)

end Lens

end Erdos749.Shard
