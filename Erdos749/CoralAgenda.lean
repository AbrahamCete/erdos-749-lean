import Erdos749.CoralWheel

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

open Polynomial

/-- A divisibility chain whose single radix jumps are small on the logarithmic scale. -/
structure Agenda (n R k : ℕ) (L : ℕ → ℕ) : Prop where
  start : L 0 = 1
  finish : L n = R
  step : ∀ i < n, ∃ t, 1 < t ∧ t^k ≤ R ∧ L (i+1) = L i * t
  divides : ∀ i ≤ n, L i ∣ R

namespace Pattern
variable (p : Pattern d n)

def radix (m : ℕ) (i : Fin n) := ((p.part i).eval ((3:ℤ)^m)).toNat

def route (m u : ℕ) := ∏ i : Fin n with i.val < u, p.radix m i

lemma route_start (m : ℕ) : p.route m 0 = 1 := by simp [route]

lemma route_step (m : ℕ) (i : Fin n) :
    p.route m (i.val+1) = p.route m i * p.radix m i := by
  have he : ({j : Fin n | j.val < i.val+1} : Finset (Fin n)) =
      insert i ({j : Fin n | j.val < i.val} : Finset (Fin n)) := by
    ext j
    simp only [mem_insert,mem_filter,mem_univ,true_and,Fin.ext_iff]
    omega
  unfold route
  rw [he,prod_insert (by simp),mul_comm]

lemma radix_cast (h : Fine p k) (hm : 0 < m) (i : Fin n) :
    (↑(p.radix m i) : ℤ) = (p.part i).eval ((3:ℤ)^m) :=
  Int.toNat_of_nonneg (by have := (h.bounds i m hm).1; omega)

lemma split (h : Fine p k) (hm : 0 < m) (u : ℕ) :
    ∃ r : ℕ, 0 < r ∧ p.route m u * r = 3^(m*d)-1 ∧
      (p.back u).eval ((3:ℤ)^m) = r := by
  let r := ∏ i : Fin n with u ≤ i.val, p.radix m i
  have hb : (p.back u).eval ((3:ℤ)^m) = r := by
    unfold back r
    rw [eval_prod,Nat.cast_prod]
    exact prod_congr rfl fun i _ => (p.radix_cast h hm i).symm
  have he : (↑(p.route m u * r) : ℤ) = (3:ℤ)^(m*d)-1 := by
    have H : p.route m u * r = ∏ i, p.radix m i := by
      simpa only [route,r,not_lt] using prod_filter_mul_prod_filter_not
        univ (fun i : Fin n => i.val < u) (p.radix m)
    rw [H,Nat.cast_prod,prod_congr rfl (fun i _ => p.radix_cast h hm i),
      ← eval_prod,p.all,eval_sub,eval_pow,eval_X,eval_one,pow_mul]
  have hi : 1 < (3:ℕ)^(m*d) :=
    one_lt_pow₀ (by decide : 1 < 3) (Nat.mul_pos hm p.pos).ne'
  have hu : p.route m u * r = 3^(m*d)-1 := by
    have hc : (↑((3:ℕ)^(m*d)-1) : ℤ) = (3:ℤ)^(m*d)-1 := by
      rw [Nat.cast_sub hi.le,Nat.cast_pow];norm_num
    exact Int.ofNat_injective (he.trans hc.symm)
  exact ⟨r,Nat.pos_of_dvd_of_pos ⟨_,hu.symm.trans (Nat.mul_comm ..)⟩ (by omega),hu,hb⟩

lemma agenda (h : Fine p k) (hm : 0 < m) :
    Agenda n (3^(m*d)-1) k (p.route m) := by
  refine ⟨p.route_start m,?_,?_,?_⟩
  · obtain ⟨r,_,he,hb⟩ := p.split h hm n
    rw [back_end,eval_one] at hb
    have : r = 1 := by omega
    simpa [this] using he
  · intro j hj
    let i : Fin n := ⟨j,hj⟩
    refine ⟨p.radix m i,?_,?_,p.route_step m i⟩
    · have h' := (h.bounds i m hm).1
      rw [← p.radix_cast h hm] at h'; exact_mod_cast h'
    · have h' := (h.bounds i m hm).2
      rw [← p.radix_cast h hm] at h'
      have ht : (p.radix m i)^k < 3^(m*d) := by exact_mod_cast h'
      omega
  · intro i _
    obtain ⟨r,_,he,_⟩ := p.split h hm i
    exact ⟨r,he.symm⟩

end Pattern

end Erdos749.Coral
