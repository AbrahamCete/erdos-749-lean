import Erdos749.CascadeRank

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! A rank-raising hit pays the full high-row price. -/

variable {p k l N j : ℕ} {S : Finset Link} {x y : Link} {f : Fin j → Link}

abbrev Draw (p N : ℕ) := Fin N → Fin N → ZMod p
abbrev Noise (p k l : ℕ) := ↥(Ico l k) → ZMod p

def extend (w : Draw p N) : Row p :=
  fun i r => if hi : i < N then if hr : r < N then w ⟨i,hi⟩ ⟨r,hr⟩ else 0 else 0

def shift (w : Draw p N) (a : Probe p l) (d : Noise p k l) : Draw p N := fun i r =>
  w i r + if hi : (i:ℕ) ∈ Ico l k then d ⟨i,hi⟩ * lift a r else 0

def rows (p N k l : ℕ) [Fact p.Prime] (S : Finset Link) (x : Link) (f : Fin j → Link) :=
  (univ : Finset (Draw p N)).filter fun w => ∀ i, f i ∈ fibre (extend w) k l S x

def accept (p N k l : ℕ) [Fact p.Prime] (S : Finset Link)
    (x : Link) (f : Fin j → Link) (y : Link) :=
  (rows p N k l S x f).filter fun w => y ∈ fibre (extend w) k l S x

lemma gap (w : Row p) (x y : Link) (i : ℕ) :
    shear w y.1 i - shear w x.1 i = ((y.1 i : ZMod p) - x.1 i) +
      ∑ n ∈ range i, w i n * ((y.1 n : ZMod p) - x.1 n) := by
  simp only [shear,mul_sub,sum_sub_distrib]
  ring

lemma shift_gap (hN : k ≤ N) (w : Draw p N) (x y : Link) (a : Probe p l) (d : Noise p k l)
    (i : ℕ) (hi : i ∈ Ico l k) :
    shear (extend (shift w a d)) y.1 i - shear (extend (shift w a d)) x.1 i =
      shear (extend w) y.1 i - shear (extend w) x.1 i + d ⟨i,hi⟩*test x y a := by
  obtain ⟨hl,hk⟩ := mem_Ico.mp hi
  have hh : test x y a = ∑ n ∈ range i, lift a n * ((y.1 n : ZMod p) - x.1 n) := by
    refine sum_subset (range_mono hl) ?_
    intro n _ hn
    simp [lift,show ¬n < l by simpa using hn]
  rw [gap,gap,hh,add_assoc,Finset.mul_sum,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have h₁ := hk.trans_le hN
  have h₂ := (mem_range.mp hn).trans h₁
  simp only [extend,shift,dite_eq_left h₁,dite_eq_left h₂,dite_eq_left hi]
  ring

variable [Fact p.Prime]

lemma shift_preserve (hN : k ≤ N) (a : Probe p l) (ha : ∀ i, test x (f i) a = 0)
    {w : Draw p N} (hw : w ∈ rows p N k l S x f) (d : Noise p k l) :
    shift w a d ∈ rows p N k l S x f := by
  refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
  obtain ⟨hm,hz,hh⟩ := mem_filter.mp ((mem_filter.mp hw).2 j)
  refine mem_filter.mpr ⟨hm,hz,fun i hi hj => ?_⟩
  have he := shift_gap hN w x (f j) a d i (mem_Ico.mpr ⟨hi,hj⟩)
  rw [ha j,mul_zero,add_zero,hh i hi hj,sub_self] at he
  exact (sub_eq_zero.mp he).symm

lemma shift_unique (hN : k ≤ N) {a : Probe p l} (ha : test x y a ≠ 0)
    {w r : Draw p N} (hw : y ∈ fibre (extend w) k l S x) (hr : y ∈ fibre (extend r) k l S x)
    {d c : Noise p k l} (he : shift w a d = shift r a c) :
    (w,d) = (r,c) := by
  have hd : d = c := by
    funext i
    obtain ⟨hi,hj⟩ := mem_Ico.mp i.property
    have h₁ := shift_gap hN w x y a d i i.property
    have h₂ := shift_gap hN r x y a c i i.property
    rw [he,(mem_filter.mp hw).2.2 i hi hj,sub_self,zero_add] at h₁
    rw [(mem_filter.mp hr).2.2 i hi hj,sub_self,zero_add] at h₂
    exact mul_right_cancel₀ ha (h₁.symm.trans h₂)
  subst c
  refine Prod.ext ?_ rfl
  change w = r
  funext i n
  exact add_right_cancel (congrFun (congrFun he i) n)

lemma fresh_count (hN : k ≤ N) (h : Fresh p l x f y) :
    (accept p N k l S x f y).card * p^(k-l) ≤ (rows p N k l S x f).card := by
  obtain ⟨a,ha,hv⟩ := h
  have hd : (univ : Finset (Noise p k l)).card = p^(k-l) := by simp [Noise,ZMod.card]
  rw [← hd,← card_product]
  apply card_le_card_of_injOn (fun wd => shift wd.1 a wd.2)
  · exact fun _ h => shift_preserve hN a ha (mem_filter.mp (mem_product.mp h).1).1 _
  · intro b hb r hr he
    exact shift_unique hN hv (mem_filter.mp (mem_product.mp hb).1).2
      (mem_filter.mp (mem_product.mp hr).1).2 he

end Erdos749.Cascade
