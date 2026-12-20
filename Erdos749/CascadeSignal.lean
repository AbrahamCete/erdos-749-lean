import Erdos749.CascadeWord

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

abbrev Row (p : ℕ) := ℕ → ℕ → ZMod p

variable {p k l A : ℕ} {R : Row p} {v u : Word} {x y z : Link}

def shear (R : Row p) (v : Word) (i : ℕ) : ZMod p :=
  v i + ∑ j ∈ range i, R i j * v j

def High (R : Row p) (k l : ℕ) (u v : Word) :=
  ∀ i, l ≤ i → i < k → shear R u i = shear R v i

def Same (R : Row p) (k l : ℕ) (x y : Link) := Aligned l x y ∧ High R k l x.1 y.1

def fibre (R : Row p) (k l : ℕ) (S : Finset Link) (x : Link) :=
  S.filter (Same R k l x)

lemma Same.refl (R : Row p) (k l) (x) : Same R k l x x :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

lemma Same.symm (h : Same R k l x y) : Same R k l y x :=
  ⟨h.1.symm,fun i hi hj => (h.2 i hi hj).symm⟩

lemma Same.trans (h : Same R k l x y) (e : Same R k l y z) : Same R k l x z :=
  ⟨h.1.trans e.1,fun i hi hj => (h.2 i hi hj).trans (e.2 i hi hj)⟩

lemma cast_inj {a b : ℕ} (ha : a < p) (hb : b < p) (e : (a : ZMod p) = b) : a = b := by
  simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
    using congrArg ZMod.val e

lemma high_inj (hp : A ≤ p) (hu : Short k A u) (hv : Short k A v)
    (hl : ∀ i < l, u i = v i) (hh : High R k l u v) : u = v := by
  apply hu.eq hv
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i < l
    · exact hl _ h
    have e := hh i (by omega) hi
    have he : ∑ j ∈ range i, R i j * u j = ∑ j ∈ range i, R i j * v j := by
      exact sum_congr rfl fun j hj => by rw [ih j (mem_range.mp hj) ((mem_range.mp hj).trans hi)]
    rw [shear,shear,he] at e
    exact cast_inj ((hu.1 i hi).trans_le hp) ((hv.1 i hi).trans_le hp) (add_right_cancel e)

lemma aligned_right (hx : Short l A x.2) (hy : Short l A y.2)
    (he : Aligned l x y) (h : ∀ i < l, x.1 i = y.1 i) : x.2 = y.2 := by
  exact hx.eq hy fun i hi => by have := he i hi; have := h i hi; omega

lemma same_inj (hp : A ≤ p) (hx : Short k A x.1) (hy : Short k A y.1)
    (hx' : Short l A x.2) (hy' : Short l A y.2)
    (he : Same R k l x y) (h : ∀ i < l, x.1 i = y.1 i) : x = y :=
  Prod.ext (high_inj hp hx hy h he.2) (aligned_right hx' hy' he.1 h)

lemma shear_join (R : Row p) (A : ℕ) (x z : Word) (i : ℕ) :
    shear R (join A x z) i = shear R x i + (2*A:ZMod p) * shear R z i := by
  simp only [shear,join,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,mul_add,
    sum_add_distrib,Finset.mul_sum]
  have h : ∑ j ∈ range i, R i j * (2*(A:ZMod p)*z j) =
      ∑ j ∈ range i, 2*(A:ZMod p)*(R i j*z j) := by
    exact sum_congr rfl (fun _ _ => by ring)
  rw [h]; ring

lemma shear_add (R : Row p) (x z : Word) (i : ℕ) :
    shear R (x+z) i = shear R x i + shear R z i := by
  simp only [shear,Pi.add_apply,Nat.cast_add,mul_add,sum_add_distrib]
  ring

lemma cancel_shift [Fact p.Prime] (hp : 2*A < p) (ha : 0 < A)
    (X Y U V : Word) (h : Same R k l
      (join A X (U+x.1),join A Y (V+x.2)) (join A X (U+y.1),join A Y (V+y.2))) :
    Same R k l x y := by
  constructor
  · intro i hi
    have e := h.1 i hi
    simp only [join, Pi.add_apply] at e
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2*A)
    linarith
  · have hn : (2*(A:ZMod p)) ≠ 0 := by
      intro he
      have hh : ((2*A:ℕ) : ZMod p) = (0:ℕ) := by simpa using he
      have := cast_inj hp (by omega : 0 < p) hh
      omega
    intro i hi hj
    have e := h.2 i hi hj
    simp only [shear_join,shear_add] at e
    exact add_left_cancel (mul_left_cancel₀ hn (add_left_cancel e))

end Erdos749.Cascade
