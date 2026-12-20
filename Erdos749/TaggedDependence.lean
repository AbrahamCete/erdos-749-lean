import Erdos749.TaggedTable

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

/-! Conditioning on previously successful rows need not leave an
arbitrary new equation uniform. This dichotomy keeps the cost of rank
defects independent of the two shell lengths. -/

variable (s : Scheme) {k l j : ℕ}

abbrev Probe (l : ℕ) := Fin l → s.K
def lift (a : s.Probe l) (i : ℕ) := if hi : i < l then a ⟨i,hi⟩ else 0
def test (u v : s.Link k l) (a : s.Probe l) :=
  ∑ i ∈ range l, s.lift a i * ((s.z v.1 i : s.K) - s.z u.1 i)

def Separate (u : s.Link k l) (f : Fin j → s.Link k l) (v : s.Link k l) :=
  ∃ a : s.Probe l, (∀ i, s.test u (f i) a = 0) ∧ s.test u v a ≠ 0

def signature (u : s.Link k l) (f : Fin j → s.Link k l) (a : s.Probe l) :=
  fun i => s.test u (f i) a

abbrev Rule (j : ℕ) := (Fin j → s.K) → s.K
def Predicts (u : s.Link k l) (f : Fin j → s.Link k l) (v : s.Link k l) (r : s.Rule j) :=
  ∀ a, r (s.signature u f a) = s.test u v a

variable {u v b : s.Link k l} {f : Fin j → s.Link k l}

lemma test_sub (a c : s.Probe l) : s.test u v (a-c) = s.test u v a - s.test u v c := by
  simp only [test,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp [lift,mem_range.mp hi,sub_mul]

lemma predict (h : ¬s.Separate u f v) : ∃ r, s.Predicts u f v r := by
  classical
  have he (a c : s.Probe l) (hh : s.signature u f a = s.signature u f c) :
      s.test u v a = s.test u v c := by
    by_contra hn
    refine h ⟨a-c,fun i => ?_,?_⟩
    · rw [s.test_sub,sub_eq_zero]
      exact congrFun hh i
    · rw [s.test_sub]
      exact sub_ne_zero.mpr hn
  let R (x : Fin j → s.K) :=
    if h : ∃ a, s.signature u f a = x then s.test u v h.choose else 0
  refine ⟨R,fun a => ?_⟩
  have ha : ∃ c, s.signature u f c = s.signature u f a := ⟨a,rfl⟩
  rw [show R (s.signature u f a) = s.test u v ha.choose by simp only [R,dite_eq_left ha]]
  exact he _ _ ha.choose_spec

lemma test_single (i : ℕ) (hi : i < l) :
    s.test u v (fun j => if (j:ℕ) = i then 1 else 0) =
      (s.z v.1 i : s.K) - s.z u.1 i := by
  unfold test
  calc
    _ = ∑ n ∈ range l, if n = i then (s.z v.1 n : s.K) - s.z u.1 n else 0 := by
      refine sum_congr rfl fun n hn => ?_
      simp only [lift,dite_eq_left (mem_range.mp hn)]
      split <;> simp
    _ = _ := by simp [hi]

lemma predicts_unique {w : s.Table} (hv : v ∈ s.fibre w u) (hb : b ∈ s.fibre w u)
    {r : s.Rule j} (hp : s.Predicts u f v r) (hq : s.Predicts u f b r) : v = b := by
  apply s.fibre_unique hv hb
  intro i hi
  have he (a) := (hp a).symm.trans (hq a)
  have hn := he (fun j => if (j:ℕ) = i then 1 else 0)
  rw [s.test_single i hi,s.test_single i hi] at hn
  exact sub_left_inj.mp hn

lemma dependent_count (w : s.Table) (u : s.Link k l) (f : Fin j → s.Link k l) :
    ((s.fibre w u).filter fun v => ¬s.Separate u f v).card ≤ s.modulus^(s.modulus^j) := by
  let U := (s.fibre w u).filter fun v => ¬s.Separate u f v
  have he : U.card ≤ (univ : Finset (s.Rule j)).card := by
    let r := fun v => if h : ¬s.Separate u f v then (s.predict h).choose else fun _ => 0
    have hr (v) (hv : v ∈ U) : s.Predicts u f v (r v) := by
      have hh := (mem_filter.mp hv).2
      simpa only [r,dite_eq_left hh] using (s.predict hh).choose_spec
    apply card_le_card_of_injOn r (fun _ _ => mem_univ _)
    intro v hv b hb hb'
    refine s.predicts_unique (mem_filter.mp hv).1 (mem_filter.mp hb).1 (hr v hv) ?_
    rw [hb']
    exact hr b hb
  simpa [U,Rule,K,ZMod.card] using he

end Erdos749.Tagged.Scheme
