import Erdos749.CascadeShift

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

open Erdos749.Tagged.Scheme (flip_sum tuples tuples_card tuples_mem)

variable {p k l N j m T : ℕ} [Fact p.Prime] {S : Finset Link} {x : Link}

def space (p N : ℕ) [Fact p.Prime] := (univ : Finset (Draw p N))

lemma fresh_total (hN : k ≤ N)
    (ht : (S.filter (Aligned l x)).card ≤ T*p^(k-l)) (f : Fin j → Link) :
    (∑ w ∈ rows p N k l S x f,
      ((fibre (extend w) k l S x).filter (Fresh p l x f)).card) ≤
      T * (rows p N k l S x f).card := by
  let B := (S.filter (Aligned l x)).filter (Fresh p l x f)
  let F := fun w : Draw p N => (fibre (extend w) k l S x).filter (Fresh p l x f)
  have he := flip_sum (rows p N k l S x f) B F (accept p N k l S x f)
    (fun _ _ _ hv => by
      obtain ⟨hv,hh⟩ := mem_filter.mp hv
      obtain ⟨hv,ha,_⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨hv,ha⟩,hh⟩)
    (fun _ _ => filter_subset _ _)
    (fun w hw v hv => by simp only [F,accept,mem_filter,hw,(mem_filter.mp hv).2,
      and_true,true_and]) (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at he
  rw [he]
  apply le_of_mul_le_mul_right _ (pow_pos (Fact.out (p := p.Prime)).pos (k-l))
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _v ∈ B, (rows p N k l S x f).card :=
      sum_le_sum fun _ hv => fresh_count hN (mem_filter.mp hv).2
    _ ≤ (S.filter (Aligned l x)).card * (rows p N k l S x f).card := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_filter_le _ _)
    _ ≤ _ := (Nat.mul_le_mul_right _ ht).trans (le_of_eq (by ring))

lemma total (hN : k ≤ N) (hs : Bounded p k l S)
    (ht : (S.filter (Aligned l x)).card ≤ T*p^(k-l)) (f : Fin j → Link) (hj : j ≤ m) :
    (∑ w ∈ rows p N k l S x f, (fibre (extend w) k l S x).card) ≤
      (T+p^(p^m)) * (rows p N k l S x f).card := by
  rw [add_mul]
  conv_lhs =>
    arg 2; ext w
    rw [← card_filter_add_card_filter_not (Fresh p l x f)]
  rw [sum_add_distrib]
  apply Nat.add_le_add (fresh_total hN ht f)
  rw [mul_comm,← smul_eq_mul,← sum_const]
  have hp := (Fact.out (p := p.Prime)).pos
  exact sum_le_sum fun w _ => (dependent_count hs (extend w) x f).trans
    (Nat.pow_le_pow_right hp (Nat.pow_le_pow_right hp hj))

lemma sum_rows (k l) (S : Finset Link) (x : Link) (j : ℕ) (w : Draw p N → ℕ) :
    (∑ r ∈ space p N, (fibre (extend r) k l S x).card^j * w r) =
      ∑ f ∈ tuples S j, ∑ r ∈ rows p N k l S x f, w r := by
  simpa only [tuples_card] using flip_sum (space p N) (tuples S j)
    (fun r : Draw p N => tuples (fibre (extend r) k l S x) j) (rows p N k l S x)
    (fun _ _ _ hf => tuples_mem.mpr fun i => (mem_filter.mp (tuples_mem.mp hf i)).1)
    (fun _ _ => subset_univ _) (fun _ _ _ _ => by simp [rows,tuples_mem]) w

theorem moment (hN : k ≤ N) (hs : Bounded p k l S)
    (ht : (S.filter (Aligned l x)).card ≤ T*p^(k-l)) (hj : j ≤ m) :
    (∑ w ∈ space p N, (fibre (extend w) k l S x).card^j) ≤
      (T+p^(p^m))^j * (space p N).card := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₀ : j ≤ m := by omega
    specialize ih h₀
    simp only [pow_succ]
    rw [sum_rows k l S x j (fun r : Draw p N => (fibre (extend r) k l S x).card)]
    calc
      _ ≤ ∑ _f ∈ tuples S j, (T+p^(p^m)) * (rows p N k l S x _f).card :=
        sum_le_sum fun f _ => total hN hs ht f h₀
      _ = (T+p^(p^m)) * ∑ r ∈ space p N, (fibre (extend r) k l S x).card^j := by
        have he := sum_rows k l S x j (fun _ : Draw p N => 1)
        simp only [mul_one,sum_const,smul_eq_mul] at he
        rw [← Finset.mul_sum,he]
      _ ≤ _ := (Nat.mul_le_mul_left _ ih).trans (le_of_eq (by ring))

end Erdos749.Cascade
