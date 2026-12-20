import Erdos749.TwinBaseMinor

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade.TwinBase

/-! A fresh triple costs two independent tests at every high row. -/

variable {k l N p A : ℕ} {S : Finset Link} {x y z : Link}

lemma scale (x y : Link) (a : Probe p l) (d : ZMod p) :
    test x y (d • a) = d * test x y a := by
  rw [test,test,Finset.mul_sum]
  exact sum_congr rfl fun i hi => by
    simp [lift,mem_range.mp hi,mul_assoc]

lemma observed (h : Aligned l x y) (i : ℕ) (hi : i < l) :
    test x y (fun j : Fin l => if (j:ℕ) = i then 1 else 0 : Probe p l) =
      -(delta x.2 y.2 i : ZMod p) := by
  rw [test_single _ hi]
  have he : (y.1 i:ℤ) - x.1 i = -delta x.2 y.2 i := by
    have := h i hi
    unfold delta
    omega
  exact_mod_cast congrArg (fun t : ℤ => (t : ZMod p)) he

lemma fresh (hu : Short l A x.2) (hv : Short l A y.2) (hw : Short l A z.2)
    (hb : radius l x.2 = radius l y.2) (hc : radius l x.2 = radius l z.2)
    (hab : x.2 ≠ y.2) (hac : x.2 ≠ z.2) (hbc : y.2 ≠ z.2)
    (hxy : Aligned l x y) (hxz : Aligned l x z)
    (hp : A*A*2 ≤ p) : Fresh p l x (fun _ : Fin 1 => y) z := by
  obtain ⟨i,hi,j,hj,he⟩ := independent hu hv hw hb hc hab hac hbc
  let e (i : ℕ) : Probe p l := fun j => if (j:ℕ) = i then 1 else 0
  let d (i : ℕ) := (delta x.2 y.2 i : ZMod p)
  refine ⟨d i • e j - d j • e i,fun _ => ?_,?_⟩
  · rw [test_sub,scale,scale,observed hxy _ hj,observed hxy _ hi]
    unfold d
    ring
  · have hh := minor hu hv hw hp hi hj he
    rw [test_sub,scale,scale,observed hxz _ hj,observed hxz _ hi]
    unfold d
    unfold det at hh
    push_cast only [Int.cast_sub,Int.cast_mul] at hh
    exact fun hz => hh (by linear_combination -hz)

variable [Fact p.Prime]

def pairEvent (p N k l : ℕ) [Fact p.Prime] (x y z : Link) :=
  (space p N).filter fun w => Same (extend w) k l x y ∧ Same (extend w) k l x z

lemma pair_count (hN : k ≤ N) (hs : Bounded p k l S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hne : x ≠ y)
    (hf : Fresh p l x (fun _ : Fin 1 => y) z) :
    (pairEvent p N k l x y z).card * (p^(k-l))^2 ≤ (space p N).card := by
  let f := fun _ : Fin 1 => y
  have hh : pairEvent p N k l x y z ⊆ accept p N k l S x f z := by
    intro w hw
    obtain ⟨hw,hm,hn⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hw,fun _ => mem_filter.mpr ⟨hy,hm⟩⟩,
      mem_filter.mpr ⟨hz,hn⟩⟩
  have ha : rows p N k l S x f ⊆ (space p N).filter fun w => Same (extend w) k l x y :=
    fun w hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ((mem_filter.mp hw).2 0)).2⟩
  rw [sq,← mul_assoc]
  exact (Nat.mul_le_mul_right _ (((Nat.mul_le_mul_right _ (card_le_card hh)).trans
    (fresh_count hN hf)).trans (card_le_card ha))).trans (one_hit hN hs hx hy hne)

end Erdos749.Cascade.TwinBase
