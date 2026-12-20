import Erdos749.ShardRank

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Shard

namespace Lens

/-! A fresh direction buys one field factor per high *output*, not per
input half. The draw has at least twice as many columns as outputs. -/

variable {p k l N j : ℕ} (s : Lens p) {S : Finset Link} {x y : Link} {f : Fin j → Link}

def disturb (w : Draw p N) (a : Probe p (2*l)) (d : Noise p k l) : Draw p N := fun i r =>
  w i r + if hi : (i:ℕ) ∈ Ico l k then d ⟨i,hi⟩ * lift a r else 0

def holds (N k l : ℕ) [Fact p.Prime] (S : Finset Link) (x : Link) (f : Fin j → Link) :=
  (univ : Finset (Draw p N)).filter fun w => ∀ i, f i ∈ s.cluster (extend w) k l S x

def also (N k l : ℕ) [Fact p.Prime] (S : Finset Link)
    (x : Link) (f : Fin j → Link) (y : Link) :=
  (s.holds N k l S x f).filter fun w => y ∈ s.cluster (extend w) k l S x

lemma gap (w : Row p) (x y : Link) (i : ℕ) :
    s.trace w y.1 i - s.trace w x.1 i = ((s.lead y.1 i : ZMod p) - s.lead x.1 i) +
      ∑ n ∈ range (2*i), w i n * ((s.split y.1 n : ZMod p) - s.split x.1 n) := by
  simp only [trace,mul_sub,sum_sub_distrib]
  ring

lemma shift_gap (hN : 2*k ≤ N) (w : Draw p N) (x y : Link) (a : Probe p (2*l)) (d : Noise p k l)
    (i : ℕ) (hi : i ∈ Ico l k) :
    s.trace (extend (disturb w a d)) y.1 i - s.trace (extend (disturb w a d)) x.1 i =
      s.trace (extend w) y.1 i - s.trace (extend w) x.1 i + d ⟨i,hi⟩*test (s.spread x) (s.spread y) a := by
  obtain ⟨hl,hk⟩ := mem_Ico.mp hi
  have hh : test (s.spread x) (s.spread y) a = ∑ n ∈ range (2*i), lift a n * ((s.split y.1 n : ZMod p) - s.split x.1 n) := by
    refine sum_subset (range_mono (Nat.mul_le_mul_left 2 hl)) ?_
    intro n _ hn
    simp [lift,show ¬n < 2*l by simpa using hn]
  rw [s.gap,s.gap,hh,add_assoc,Finset.mul_sum,← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have h₁ : i < N := by omega
  have h₂ : n < N := by have := mem_range.mp hn; omega
  simp only [extend,disturb,dite_eq_left h₁,dite_eq_left h₂,dite_eq_left hi]
  ring

variable [Fact p.Prime]

lemma shift_preserve (hN : 2*k ≤ N) (a : Probe p (2*l)) (ha : ∀ i, test (s.spread x) (s.spread (f i)) a = 0)
    {w : Draw p N} (hw : w ∈ s.holds N k l S x f) (d : Noise p k l) :
    disturb w a d ∈ s.holds N k l S x f := by
  refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
  obtain ⟨hm,hz,hh⟩ := mem_filter.mp ((mem_filter.mp hw).2 j)
  refine mem_filter.mpr ⟨hm,hz,fun i hi hj => ?_⟩
  have he := s.shift_gap hN w x (f j) a d i (mem_Ico.mpr ⟨hi,hj⟩)
  rw [ha j,mul_zero,add_zero,hh i hi hj,sub_self] at he
  exact (sub_eq_zero.mp he).symm

lemma shift_unique (hN : 2*k ≤ N) {a : Probe p (2*l)} (ha : test (s.spread x) (s.spread y) a ≠ 0)
    {w r : Draw p N} (hw : y ∈ s.cluster (extend w) k l S x) (hr : y ∈ s.cluster (extend r) k l S x)
    {d c : Noise p k l} (he : disturb w a d = disturb r a c) :
    (w,d) = (r,c) := by
  have hd : d = c := by
    funext i
    obtain ⟨hi,hj⟩ := mem_Ico.mp i.property
    have h₁ := s.shift_gap hN w x y a d i i.property
    have h₂ := s.shift_gap hN r x y a c i i.property
    rw [he,(mem_filter.mp hw).2.2 i hi hj,sub_self,zero_add] at h₁
    rw [(mem_filter.mp hr).2.2 i hi hj,sub_self,zero_add] at h₂
    exact mul_right_cancel₀ ha (h₁.symm.trans h₂)
  subst c
  refine Prod.ext ?_ rfl
  change w = r
  funext i n
  exact add_right_cancel (congrFun (congrFun he i) n)

lemma fresh_count (hN : 2*k ≤ N) (h : s.Free l x f y) :
    (s.also N k l S x f y).card * p^(k-l) ≤ (s.holds N k l S x f).card := by
  obtain ⟨a,ha,hv⟩ := h
  have hd : (univ : Finset (Noise p k l)).card = p^(k-l) := by simp [Noise,ZMod.card]
  rw [← hd,← card_product]
  apply card_le_card_of_injOn (fun wd => disturb wd.1 a wd.2)
  · exact fun _ h => s.shift_preserve hN a ha (mem_filter.mp (mem_product.mp h).1).1 _
  · intro b hb r hr he
    exact s.shift_unique hN hv (mem_filter.mp (mem_product.mp hb).1).2
      (mem_filter.mp (mem_product.mp hr).1).2 he

end Lens

end Erdos749.Shard
