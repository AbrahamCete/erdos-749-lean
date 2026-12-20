import Erdos749.DuetKeys

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Duet

namespace Plan
variable (a : Plan) {p k l N : ℕ} {R : Row p} {x y : Link}


open Erdos749.Tagged.Scheme (flip_sum)

def tally (R : Row p) (k l : ℕ) (σ : a.Paint N) (x : Link) :=
  Ink.stack (fibre R k l (a.kit.pool k l) x) (a.key k l) σ x

def riskAt (N : ℕ) (R : Row p) (k l : ℕ) (x : Link) :=
  Ink.suspect (a.bank N) (fibre R k l (a.kit.pool k l) x) (a.key k l) x a.g

def bad (R : Row p) (k l : ℕ) (σ : a.Paint N) :=
  (repeaters R k l (a.kit.pool k l)).filter fun x => σ ∈ a.riskAt N R k l x

variable (hp : 2^a.D ≤ p) (hN : k ≤ N) (hs : a.start ≤ l) (ht : l < k)
include hp hN hs ht

lemma all_colours (h : a.kit.Thin R k l) (hx : x ∈ a.kit.pool k l) :
    (a.riskAt N R k l x).card * 2^(a.fare k l*a.g) ≤
      2^((3*k)*(a.g+1)) * Ink.population (a.bank N) := by
  exact Ink.price (a.bank N) (fibre R k l (a.kit.pool k l) x) (a.key k l)
    (fun _ hy => a.member hN hs ht (mem_filter.mp hy).1)
    (fun _ hy _ hz => a.unique hp hs ht (mem_filter.mp hy).1 (mem_filter.mp hz).1
      ((mem_filter.mp hy).2.symm.trans (mem_filter.mp hz).2)) x a.g (3*k) (h _ hx)

lemma expected (h : a.kit.Thin R k l) :
    (∑ σ : a.Paint N, (a.bad R k l σ).card) * 2^(a.fare k l*a.g) ≤
      (repeaters R k l (a.kit.pool k l)).card *
        (2^((3*k)*(a.g+1)) * Fintype.card (a.Paint N)) := by
  let T := repeaters R k l (a.kit.pool k l)
  have he := flip_sum univ T (a.bad R k l) (a.riskAt N R k l)
    (fun _ _ => filter_subset _ _) (fun _ _ => subset_univ _)
    (fun _ _ x hx => by simp [bad,show x ∈ repeaters R k l (a.kit.pool k l) from hx]) (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at he
  rw [he,Finset.sum_mul]
  apply le_trans (sum_le_sum (s := T) (fun _ hx => a.all_colours hp hN hs ht h (mem_filter.mp hx).1))
  rw [sum_const,smul_eq_mul,Ink.population]

def Pass (R : Row p) (k l : ℕ) (σ : a.Paint N) :=
  (a.bad R k l σ).card * 2^(3*k) ≤ 2^(a.kit.rate*k)

lemma pass_risk (h : a.kit.Ready R k l) : Risk univ (2^(2*k)) (a.Pass (N := N) R k l) := by
  apply Risk.markov (T := 2^(a.kit.rate*k)) (f := fun σ => (a.bad R k l σ).card * 2^(3*k))
    (by positivity) _ (fun _ _ hh => hh)
  rw [← Finset.sum_mul,card_univ]
  apply le_of_mul_le_mul_right _ (show 0 < 2^(a.fare k l*a.g) by positivity)
  have hh := Nat.mul_le_mul_right (2^(5*k)) (a.expected hp hN hs ht h.1)
  have hm := Nat.mul_le_mul_right (Fintype.card (a.Paint N)) h.2
  rw [show 5*k = 3*k+2*k by omega,pow_add _ (3*k)] at hh
  change (repeaters R k l (a.kit.pool k l)).card * 2^(5*k+(3*k)*(a.g+1)) *
      Fintype.card (a.Paint N) ≤ 2^(a.kit.rate*k+a.fare k l*a.g) * Fintype.card (a.Paint N) at hm
  rw [pow_add _ (5*k),pow_add _ (a.kit.rate*k)] at hm
  rw [show 5*k = 3*k+2*k by omega,pow_add _ (3*k)] at hm
  exact (le_trans (le_of_eq (by ring)) hh).trans (le_trans (le_of_eq (by ring))
    (hm.trans (le_of_eq (by ring))))

end Plan

end Erdos749.Duet
