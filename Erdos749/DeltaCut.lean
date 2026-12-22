import Erdos749.DeltaInverse

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! A mixed product on either ordered pair of curves satisfies one
nonzero polynomial of degree at most 2 p^4. -/

open Polynomial
variable {K : Type} [Field K] {u v w : K[X]}

lemma small_blend (a b c : K) (hu : Low n u) (hv : Low n v) (hw : Low n w) :
    Limit n (blend (C a) (C b) (C c) u v w) := by
  have hc {s : K[X]} (h : Low n s) (t : K) : Low n (s*C t) := by
    rw [mul_comm]; exact h.scale _
  unfold Limit blend
  simp only [← map_mul,← map_add,← map_neg]
  exact ⟨((hc hu _).add (hc hv _)).add (hc hw _),
    ((hc hu _).add (hc hv _)).add (hc hw _),(hu.add hv).add hw⟩

lemma small_cross (a b c x y z : K) {U : V K[X]} (h : Limit n U) :
    Limit (n+n) (cross (C a) (C b) (C c) (C x) (C y) (C z) U) :=
  small_blend a b c (((h.see_le b).mul (h.see_le c)).scale x)
    (((h.see_le c).mul (h.see_le a)).scale y) (((h.see_le a).mul (h.see_le b)).scale z)

variable {a x y z : Sky p} (F : Frame p n)

def Frame.cut (w : Sky p) (i j : Bool) : (Sky p)[X] :=
  test p i (cross (C F.a) (C F.b) (C F.c)
    (C (w/((F.a-F.b)*(F.a-F.c))))
    (C (orbit p n w/((F.b-F.c)*(F.b-F.a))))
    (C (orbit p n (orbit p n w)/((F.c-F.a)*(F.c-F.b))))
    (curve p j X))

lemma Frame.cut_eval (w : Sky p) (i j : Bool) (x : Sky p) :
    (F.cut w i j).eval x = test p i (F.inverse w (curve p j x)) := by
  unfold Frame.cut
  change evalRingHom x _ = _
  rw [map_test,map_cross,map_curve]
  simp [Frame.inverse,reflect]

lemma Frame.cut_degree (w : Sky p) (i j : Bool) : Low (2*p^4) (F.cut w i j) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [show 2*p^4 = p^2*(p^2+p^2) by ring]
  exact (small_cross _ _ _ _ _ _ (small_curve hp j)).test_le hp i

lemma Frame.change (i : Bool) :
    (curve p i (0 : Sky p)).see F.a ≠ (curve p i (1 : Sky p)).see F.a := by
  have hp := (Fact.out : p.Prime).pos
  have hh : (V.mk (1 : Sky p) 1 1).home n := by simp [V.home]
  have h₀ : (V.mk (0 : Sky p) 1 1).home n := by simp [V.home]
  cases i
  · have h := (F.live h₀ (Or.inr (Or.inl one_ne_zero))).2
    simp [curve,V.see] at *
    exact fun he => h (by linear_combination -he)
  have h := (F.live hh (Or.inl one_ne_zero)).2
  simp [curve,raw,V.see,zero_pow hp.ne',zero_pow (by positivity : p^2 ≠ 0)] at *
  exact fun he => h (by linear_combination -he)

lemma Frame.some_zero (i : Bool) : ∃ t : Sky p, (curve p i t).see F.a = 0 := by
  let P := (curve p i (X : (Sky p)[X])).see (C F.a)
  have ev (t : Sky p) : P.eval t = (curve p i t).see F.a := by
    change evalRingHom t _ = _
    rw [map_see,map_curve]; simp
  have hn : P.degree ≠ 0 := by
    intro he
    apply F.change i
    rw [← ev,← ev,eq_C_of_degree_le_zero he.le,eval_C,eval_C]
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_root P hn
  exact ⟨t,(ev t).symm.trans ht⟩

lemma Frame.cut_ne (hz : z ≠ 0) (i j : Bool) : F.cut z i j ≠ 0 := by
  intro he
  obtain ⟨t,ht⟩ := F.some_zero j
  apply F.inverse_nonzero hz i j t ht
  rw [← F.cut_eval,he,eval_zero]

end Erdos749.Delta
