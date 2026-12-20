import Erdos749.ShardSplit

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Shard

namespace Lens

variable {p k l : ℕ} (a : Lens p) {R : Row p} {u v : Word} {x y z : Link}

def trace (R : Row p) (u : Word) (i : ℕ) : ZMod p :=
  a.lead u i + ∑ j ∈ range (2*i), R i j * a.split u j

def High (R : Row p) (k l : ℕ) (u v : Word) :=
  ∀ i, l ≤ i → i < k → a.trace R u i = a.trace R v i

/-- Weak form, stable under resetting the frozen lower clocks. -/
def Match (R : Row p) (k l : ℕ) (x y : Link) :=
  Aligned l x y ∧ a.High R k l x.1 y.1

def cluster (R : Row p) (k l : ℕ) (S : Finset Link) (x : Link) :=
  S.filter (a.Match R k l x)

lemma Match.refl (R : Row p) (k l) (x) : a.Match R k l x x :=
  ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩

variable {a} in
lemma Match.symm (h : a.Match R k l x y) : a.Match R k l y x :=
  ⟨h.1.symm,fun i hi hj => (h.2 i hi hj).symm⟩

variable {a} in
lemma Match.trans (h : a.Match R k l x y) (e : a.Match R k l y z) : a.Match R k l x z :=
  ⟨h.1.trans e.1,fun i hi hj => (h.2 i hi hj).trans (e.2 i hi hj)⟩

lemma high_inj (hu : Short k (a.b*a.b) u) (hv : Short k (a.b*a.b) v)
    (hl : ∀ i < l, u i = v i) (hh : a.High R k l u v) : u = v := by
  apply hu.eq hv
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases h : i < l
    · exact hl _ h
    have e := hh i (by omega) hi
    have he : ∑ j ∈ range (2*i), R i j * a.split u j =
        ∑ j ∈ range (2*i), R i j * a.split v j := by
      refine sum_congr rfl fun j hj => ?_
      have hj' := mem_range.mp hj
      simp only [split,ih (j/2) (by omega) (by omega)]
    rw [trace,trace,he] at e
    have h₁ := a.small hu hi
    have h₂ := a.small hv hi
    have := a.room
    exact a.lead_inj (cast_inj (by omega) (by omega) (add_right_cancel e))

lemma match_inj (hx : Short k (a.b*a.b) x.1) (hy : Short k (a.b*a.b) y.1)
    (hx' : Short l (a.b*a.b) x.2) (hy' : Short l (a.b*a.b) y.2)
    (he : a.Match R k l x y) (h : ∀ i < l, x.1 i = y.1 i) : x = y :=
  Prod.ext (a.high_inj hx hy h he.2) (aligned_right hx' hy' he.1 h)

def write (R : Row p) (k : ℕ) (u : Word) : Word :=
  fun i => if i < k then (a.trace R u i).val else 0
def send (R : Row p) (k l : ℕ) (x : Link) : Link := (a.write R k x.1,a.write R l x.2)

variable [Fact p.Prime]

lemma small_write (R : Row p) (k) (u) : Short k p (a.write R k u) := by
  constructor
  · intro i hi
    simpa only [write,hi,ite_true] using ZMod.val_lt (a.trace R u i)
  · intro i hi
    simp [write,not_lt.mpr hi]

lemma cast_write (R : Row p) (u : Word) {i : ℕ} (hi : i < k) :
    (a.write R k u i : ZMod p) = a.trace R u i := by
  simp [write,hi]

lemma write_inj (hu : Short k (a.b*a.b) u) (hv : Short k (a.b*a.b) v)
    (he : a.write R k u = a.write R k v) : u = v := by
  refine a.high_inj (R := R) (l := 0) hu hv (by simp) (fun i _ hi => ?_)
  rw [← a.cast_write _ _ hi,he,a.cast_write _ _ hi]

lemma low (hl : l ≤ k) (hx : Short k (a.b*a.b) x.1) (hy : Short k (a.b*a.b) y.1)
    (hx' : Short l (a.b*a.b) x.2) (hy' : Short l (a.b*a.b) y.2)
    (hh : Aligned l (a.send R k l x) (a.send R k l y)) :
    Aligned (2*l) (a.spread x) (a.spread y) := by
  have he (i : ℕ) (hi : i < l) : a.trace R x.1 i + a.trace R x.2 i =
      a.trace R y.1 i + a.trace R y.2 i := by
    have h := congrArg (fun t : ℕ => (t : ZMod p)) (hh _ hi)
    simpa only [send,Nat.cast_add,a.cast_write _ _ hi,a.cast_write _ _ (hi.trans_le hl)] using h
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let i := j/2
    have hi : i < l := by omega
    have hs : ∑ n ∈ range (2*i), R i n*(a.split x.1 n + a.split x.2 n : ZMod p) =
        ∑ n ∈ range (2*i), R i n*(a.split y.1 n + a.split y.2 n : ZMod p) := by
      refine sum_congr rfl fun n hn => ?_
      have := mem_range.mp hn
      have hh := congrArg (fun t : ℕ => (t : ZMod p)) (ih n (by omega) (by omega))
      simp only [spread,Nat.cast_add] at hh
      rw [hh]
    simp only [mul_add,sum_add_distrib] at hs
    have eq : ((a.lead x.1 i + a.lead x.2 i : ℕ) : ZMod p) =
        ((a.lead y.1 i + a.lead y.2 i : ℕ) : ZMod p) := by
      simp only [Nat.cast_add]
      have h := he i hi
      unfold trace at h
      linear_combination h - hs
    have hb (w : Link) (hu : Short k (a.b*a.b) w.1) (hv : Short l (a.b*a.b) w.2) :
        a.lead w.1 i + a.lead w.2 i < p := by
      have := a.room
      have := a.small hu (hi.trans_le hl)
      have := a.small hv hi
      omega
    exact a.sum_inj (cast_inj (hb x hx hx') (hb y hy hy') eq) _ rfl

lemma transfer {q : ℕ} (hq : p ≤ q) (hl : l ≤ k) (hx : Short k (a.b*a.b) x.1)
    (hy : Short k (a.b*a.b) y.1) (hx' : Short l (a.b*a.b) x.2)
    (hy' : Short l (a.b*a.b) y.2)
    (hh : Same (0 : Row q) k l (a.send R k l x) (a.send R k l y)) :
    a.Match R k l x y ∧ Aligned (2*l) (a.spread x) (a.spread y) := by
  have he := a.low hl hx hy hx' hy' hh.1
  refine ⟨⟨a.together he,fun i hi hj => ?_⟩,he⟩
  have h := hh.2 i hi hj
  simp only [shear,send,Pi.zero_apply,zero_mul,sum_const_zero,add_zero] at h
  have hw := cast_inj (((a.small_write R k x.1).1 _ hj).trans_le hq)
    (((a.small_write R k y.1).1 _ hj).trans_le hq) h
  rw [← a.cast_write _ _ hj,hw,a.cast_write _ _ hj]

end Lens

end Erdos749.Shard
