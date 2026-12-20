import Erdos749.CascadeSignal

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! The shear can be tested on any bounded alphabet, including both
intermediate full pools. Dependent hits cost a constant even when the
unconditioned full-pool fibre size grows exponentially. -/

variable {p k l j : ℕ} {S : Finset Link} {R : Row p} {x y z : Link}

def Bounded (p k l : ℕ) (S : Finset Link) : Prop :=
  ∀ x ∈ S, Short k p x.1 ∧ Short l p x.2

abbrev Probe (p l : ℕ) := Fin l → ZMod p
abbrev Rule (p j : ℕ) := (Fin j → ZMod p) → ZMod p
def lift (a : Probe p l) (i : ℕ) := if hi : i < l then a ⟨i,hi⟩ else 0
def test (x y : Link) (a : Probe p l) :=
  ∑ i ∈ range l, lift a i * ((y.1 i : ZMod p) - x.1 i)
def Fresh (p l : ℕ) (x : Link) (f : Fin j → Link) (y : Link) :=
  ∃ a : Probe p l, (∀ i, test x (f i) a = 0) ∧ test x y a ≠ 0

def signature (x : Link) (f : Fin j → Link) (a : Probe p l) :=
  fun i => test x (f i) a

def Predicts (l : ℕ) (x : Link) (f : Fin j → Link) (y : Link) (r : Rule p j) :=
  ∀ a : Probe p l, r (signature x f a) = test x y a

variable {f : Fin j → Link}

lemma test_sub (a c : Probe p l) : test x y (a-c) = test x y a - test x y c := by
  simp only [test,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp [lift,mem_range.mp hi,sub_mul]

lemma predict (h : ¬Fresh p l x f y) : ∃ r : Rule p j, Predicts l x f y r := by
  have he (a c : Probe p l) (hh : signature x f a = signature x f c) :
      test x y a = test x y c := by
    by_contra hn
    refine h ⟨a-c,fun i => ?_,?_⟩
    · rw [test_sub,sub_eq_zero]
      exact congrFun hh i
    · rw [test_sub]
      exact sub_ne_zero.mpr hn
  let r (w : Fin j → ZMod p) :=
    if h : ∃ a : Probe p l, signature x f a = w then test x y h.choose else 0
  refine ⟨r,fun a => ?_⟩
  have ha : ∃ c : Probe p l, signature x f c = signature x f a := ⟨a,rfl⟩
  simp only [r,dite_eq_left ha]
  exact he _ _ ha.choose_spec

lemma test_single (i : ℕ) (hi : i < l) :
    test x y (fun j : Fin l => if (j:ℕ) = i then 1 else 0 : Probe p l) =
      (y.1 i : ZMod p) - x.1 i := by
  unfold test
  calc
    _ = ∑ n ∈ range l, if n = i then (y.1 n : ZMod p) - x.1 n else 0 := by
      refine sum_congr rfl fun n hn => ?_
      simp only [lift,dite_eq_left (mem_range.mp hn)]
      split <;> simp
    _ = _ := by simp [hi]

lemma from_tests (hs : Bounded p k l S) (hy : y ∈ S) (hz : z ∈ S)
    (he : Same R k l y z) (hh : ∀ a : Probe p l, test x y a = test x z a) :
    y = z := by
  obtain ⟨hu,hv⟩ := hs _ hy
  obtain ⟨ha,hb⟩ := hs _ hz
  apply same_inj le_rfl hu ha hv hb he
  intro i hi
  by_cases hik : i < k
  · have hn := hh (fun j => if (j:ℕ) = i then 1 else 0)
    rw [test_single i hi,test_single i hi] at hn
    exact cast_inj (hu.1 i hik) (ha.1 i hik) (sub_left_inj.mp hn)
  · rw [hu.2 _ (by omega),ha.2 _ (by omega)]

lemma dependent_count [Fact p.Prime] (hs : Bounded p k l S) (R : Row p) (x : Link) (f : Fin j → Link) :
    ((fibre R k l S x).filter fun y => ¬Fresh p l x f y).card ≤ p^(p^j) := by
  let U := (fibre R k l S x).filter fun y => ¬Fresh p l x f y
  have he : U.card ≤ (univ : Finset (Rule p j)).card := by
    let r := fun y => if h : ¬Fresh p l x f y then (predict h).choose else fun _ => 0
    have hr (y) (hy : y ∈ U) : Predicts l x f y (r y) := by
      have hh := (mem_filter.mp hy).2
      simpa only [r,dite_eq_left hh] using (predict hh).choose_spec
    apply card_le_card_of_injOn r (fun _ _ => mem_univ _)
    intro y hy z hz hh
    obtain ⟨hay,hby⟩ := mem_filter.mp (mem_filter.mp hy).1
    obtain ⟨haz,hbz⟩ := mem_filter.mp (mem_filter.mp hz).1
    exact from_tests (x := x) hs hay haz (hby.symm.trans hbz)
      (fun a => ((hr y hy a).symm.trans (congrFun hh _)).trans (hr z hz a))
  simpa [U,Rule,ZMod.card] using he

end Erdos749.Cascade
