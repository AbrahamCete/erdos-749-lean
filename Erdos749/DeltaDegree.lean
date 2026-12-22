import Erdos749.DeltaCurves

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ}

/-! The two equations have homogeneous degrees p+1 and p².
The bounds are in p, not in the size of the ground field. -/

open Polynomial
variable {F R S : Type} [Field F] [CommRing R] [CommRing S]

def V.map (v : V R) (f : R →+* S) : V S := ⟨f v.x,f v.y,f v.z⟩

lemma map_axis (f : R →+* S) (a b : R) :
    (axis a b).map f = axis (f a) (f b) := by simp [V.map,axis]

lemma map_see (f : R →+* S) (v : V R) (a : R) :
    f (v.see a) = (v.map f).see (f a) := by simp [V.map,V.see]

lemma map_curve (f : R →+* S) (b : Bool) (x : R) :
    (curve p b x).map f = curve p b (f x) := by cases b <;> simp [curve,raw,V.map]

lemma map_test (f : R →+* S) (b : Bool) (v : V R) :
    f (test p b v) = test p b (v.map f) := by cases b <;> simp [test,bend,V.map]

def Low (n : ℕ) (u : F[X]) := u.natDegree ≤ n

variable {u v w : F[X]}

lemma Low.up (h : Low n u) (hn : n ≤ m) : Low m u := le_trans h hn
lemma Low.add (h : Low n u) (h' : Low n v) : Low n (u+v) :=
  (natDegree_add_le u v).trans (max_le h h')
lemma Low.sub (h : Low n u) (h' : Low n v) : Low n (u-v) :=
  (natDegree_sub_le u v).trans (max_le h h')
lemma Low.mul (h : Low n u) (h' : Low m v) : Low (n+m) (u*v) :=
  natDegree_mul_le.trans (Nat.add_le_add h h')
lemma Low.pow (h : Low n u) (k : ℕ) : Low (k*n) (u^k) :=
  natDegree_pow_le.trans (Nat.mul_le_mul_left _ h)
lemma Low.scale (h : Low n u) (a : F) : Low n (C a * u) :=
  (natDegree_mul_le.trans (by rw [natDegree_C,zero_add]; exact h))
lemma Low.constant (n : ℕ) (a : F) : Low n (C a) := by simp [Low]
lemma Low.roots (h : Low n u) : u.roots.toFinset.card ≤ n :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans h)

def Limit (n : ℕ) (v : V F[X]) := Low n v.x ∧ Low n v.y ∧ Low n v.z

lemma Limit.test_le {U : V F[X]} (h : Limit n U) (hp : 2 ≤ p) (b : Bool) :
    Low (p^2*n) (test p b U) := by
  obtain ⟨hx,hy,hz⟩ := h
  have hh : Low ((p+1)*n) (bend p U) :=
    (((hx.pow p).mul hz).up (by rw [add_mul,one_mul])).sub (hy.pow (p+1))
  cases b
  · exact hh.up (Nat.mul_le_mul_right _ (by nlinarith : p+1 ≤ p^2))
  have he : n+(p-1)*((p+1)*n) = p^2*n := by
    have hh : 1 + (p-1)*(p+1) = p^2 := by
      rw [Nat.sub_mul,one_mul]
      have : p*(p+1) = p^2+p := by ring
      have : p^2 ≥ 1 := by nlinarith
      omega
    simpa only [add_mul,one_mul,mul_assoc] using congrArg (· * n) hh
  exact ((hy.mul (hh.pow (p-1))).up he.le).sub (hx.pow _)

lemma Limit.see_le {U : V F[X]} (h : Limit n U) (a : F) :
    Low n (U.see (C a)) := by
  rw [V.see,← map_pow]
  exact (h.1.add (h.2.1.scale _)).add (h.2.2.scale _)

lemma small_curve (hp : 2 ≤ p) (i : Bool) : Limit (p^2) (curve p i (X : F[X])) := by
  have hx : Low (p^2) (X : F[X]) := by simp [Low]; nlinarith
  cases i
  · exact ⟨by simp [Low,curve],hx,by simp [Low,curve]; nlinarith⟩
  exact ⟨hx,by simp [Low,curve,raw]; nlinarith,
    (show Low (p^2) ((X : F[X])^(p^2)) by simp [Low]).add (by simp [Low])⟩

end Erdos749.Delta
