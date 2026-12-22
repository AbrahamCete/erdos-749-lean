import Erdos749.CedarGauge

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {a b c d e f g h i j k l m n q r s t u v w x y z R H L N M : ℕ}

/-! Each label remembers an entire ordered factorization, not just
the dimension. The right end of the label is the common ground field. -/

inductive Rod
  | dot
  | node (k : ℕ) (hk : 2 ≤ k) (p : Rod)

namespace Rod

def size : Rod → ℕ
  | dot => 1
  | node k _ p => k*p.size

def depth : Rod → ℕ
  | dot => 0
  | node _ _ p => p.depth+1

def bounded (L : ℕ) : Rod → Prop
  | dot => True
  | node k _ p => k ≤ L ∧ p.bounded L

def join : Rod → Rod → Rod
  | dot, q => q
  | node k h p,q => node k h (p.join q)

@[simp] lemma join_dot (p : Rod) : p.join dot = p := by
  induction p <;> simp_all [join]

@[simp] lemma join_size (p q : Rod) : (p.join q).size = p.size*q.size := by
  induction p <;> simp_all [join,size,mul_assoc]

lemma join_assoc (p q u : Rod) : (p.join q).join u = p.join (q.join u) := by
  induction p <;> simp_all [join]

lemma lower (p : Rod) : 2^p.depth ≤ p.size := by
  induction p with
  | dot => exact le_rfl
  | node k h p ih => rw [depth,size,pow_succ']; exact Nat.mul_le_mul h ih

lemma pos (p : Rod) : 0 < p.size := (Nat.one_le_two_pow).trans p.lower

def binary : ℕ → Rod
  | 0 => dot
  | d+1 => node 2 le_rfl (binary d)

@[simp] lemma binary_size (d : ℕ) : (binary d).size = 2^d := by
  induction d <;> simp_all [binary,size,pow_succ']

lemma binary_bound (hL : 2 ≤ L) (d : ℕ) : (binary d).bounded L := by
  induction d <;> simp_all [binary,bounded]

lemma binary_add (d e : ℕ) : binary (d+e) = (binary d).join (binary e) := by
  induction d with
  | zero => simp [binary,join]
  | succ d ih => rw [Nat.succ_add,binary,binary,join,ih]

lemma of_smooth (h : Smooth L n) : ∃ p : Rod, p.size = n ∧ p.bounded L := by
  obtain ⟨l,hl,rfl⟩ := h
  induction l with
  | nil => exact ⟨dot,rfl,trivial⟩
  | cons k l ih =>
    obtain ⟨hk,hk'⟩ := hl k (by simp)
    obtain ⟨p,hp,hp'⟩ := ih (fun a ha => hl a (by simp [ha]))
    exact ⟨node k hk p, by simp [size,hp],hk',hp'⟩

end Rod

abbrev Bars := List Rod

def width (U : Bars) := (U.map Rod.size).sum

@[simp] lemma width_nil : width [] = 0 := rfl
@[simp] lemma width_cons (p : Rod) (U : Bars) : width (p::U) = p.size + width U := by
  simp [width]
@[simp] lemma width_single (p : Rod) : width [p] = p.size := by simp
@[simp] lemma width_append (U V : Bars) : width (U++V) = width U + width V := by
  simp [width]
@[simp] lemma width_repeat (n : ℕ) (p : Rod) : width (List.replicate n p) = n*p.size := by
  simp [width]
@[simp] lemma width_reverse (U : Bars) : width U.reverse = width U := by simp [width]

lemma size_le_width {p : Rod} {U : Bars} (hp : p ∈ U) : p.size ≤ width U := by
  induction U with
  | nil => simp at hp
  | cons q U ih =>
    rw [width_cons]
    rcases List.mem_cons.mp hp with rfl|h
    · omega
    · exact (ih h).trans (Nat.le_add_left _ _)

def scale (U : Bars) (q : Rod) := U.map (fun p => p.join q)

@[simp] lemma scale_width (U : Bars) (q : Rod) : width (scale U q) = width U*q.size := by
  induction U <;> simp_all [scale,add_mul]

@[simp] lemma scale_length (U : Bars) (q : Rod) : (scale U q).length = U.length := by
  simp [scale]

end Erdos749.Cedar
