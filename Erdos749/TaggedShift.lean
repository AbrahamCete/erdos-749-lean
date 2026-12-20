import Erdos749.TaggedDependence

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

/-! A free functional buys one full factor of the prime modulus per
high digit, even after conditioning on an arbitrary list of old hits. -/

variable (s : Scheme) {k l N j : ℕ}

abbrev Noise (k l : ℕ) := ↥(Ico l k) → s.K

def shift (w : s.Draw N) (a : s.Probe l) (d : s.Noise k l) : s.Draw N := fun i r =>
  w i r + if hi : (i:ℕ) ∈ Ico l k then d ⟨i,hi⟩ * s.lift a r else 0

def rows (N : ℕ) (u : s.Link k l) (f : Fin j → s.Link k l) :=
  (univ : Finset (s.Draw N)).filter fun w => ∀ i, f i ∈ s.fibre (s.extend w) u

def accept (N : ℕ) (u : s.Link k l) (f : Fin j → s.Link k l) (v : s.Link k l) :=
  (s.rows N u f).filter fun w => v ∈ s.fibre (s.extend w) u

variable {u v : s.Link k l} {f : Fin j → s.Link k l}

lemma gap (w : s.Table) (i : ℕ) :
    s.Y w i v.1 - s.Y w i u.1 = ((s.z v.1 i : s.K) - s.z u.1 i) +
      ∑ n ∈ range i, w i n * ((s.z v.1 n : s.K) - s.z u.1 n) := by
  simp only [Y,mul_sub,sum_sub_distrib]
  ring

lemma shift_gap (hN : k ≤ N) (w : s.Draw N) (a : s.Probe l) (d : s.Noise k l)
    (i : ℕ) (hi : i ∈ Ico l k) :
    s.Y (s.extend (s.shift w a d)) i v.1 - s.Y (s.extend (s.shift w a d)) i u.1 =
      s.Y (s.extend w) i v.1 - s.Y (s.extend w) i u.1 + d ⟨i,hi⟩*s.test u v a := by
  obtain ⟨hl,hk⟩ := mem_Ico.mp hi
  have hh : s.test u v a =
      ∑ n ∈ range i, s.lift a n * ((s.z v.1 n : s.K) - s.z u.1 n) := by
    refine sum_subset (range_mono hl) ?_
    intro n _ hn
    simp [lift,show ¬n < l by simpa using hn]
  rw [s.gap (u := u) (v := v),s.gap (u := u) (v := v),hh,add_assoc,Finset.mul_sum,
    ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  have h₁ := hk.trans_le hN
  have h₂ := (mem_range.mp hn).trans h₁
  simp only [extend,shift,dite_eq_left h₁,dite_eq_left h₂,dite_eq_left hi]
  ring

lemma shift_preserve (hN : k ≤ N) (a : s.Probe l) (ha : ∀ i, s.test u (f i) a = 0)
    {w : s.Draw N} (hw : w ∈ s.rows N u f) (d : s.Noise k l) :
    s.shift w a d ∈ s.rows N u f := by
  refine mem_filter.mpr ⟨mem_univ _,fun j => ?_⟩
  obtain ⟨hm,hz,hh⟩ := s.mem_fibre.mp ((mem_filter.mp hw).2 j)
  refine s.mem_fibre.mpr ⟨hm,hz,fun i hi => ?_⟩
  have he := s.shift_gap (u := u) (v := f j) hN w a d i hi
  rw [ha j,mul_zero,add_zero,hh i hi,sub_self] at he
  exact (sub_eq_zero.mp he).symm

lemma shift_unique (hN : k ≤ N) {a : s.Probe l} (ha : s.test u v a ≠ 0)
    {w r : s.Draw N} (hw : v ∈ s.fibre (s.extend w) u) (hr : v ∈ s.fibre (s.extend r) u)
    {d c : s.Noise k l} (he : s.shift w a d = s.shift r a c) :
    (w,d) = (r,c) := by
  have hd : d = c := by
    funext i
    have h₁ := s.shift_gap (u := u) (v := v) hN w a d i i.property
    have h₂ := s.shift_gap (u := u) (v := v) hN r a c i i.property
    rw [he,(s.mem_fibre.mp hw).2.2 i i.property,sub_self,zero_add] at h₁
    rw [(s.mem_fibre.mp hr).2.2 i i.property,sub_self,zero_add] at h₂
    exact mul_right_cancel₀ ha (h₁.symm.trans h₂)
  subst c
  refine Prod.ext ?_ rfl
  change w = r
  funext i n
  exact add_right_cancel (congrFun (congrFun he i) n)

lemma separate_count (hN : k ≤ N) (h : s.Separate u f v) :
    (s.accept N u f v).card * s.modulus^(k-l) ≤ (s.rows N u f).card := by
  obtain ⟨a,ha,hv⟩ := h
  have hd : (univ : Finset (s.Noise k l)).card = s.modulus^(k-l) := by
    simp [Noise,K,ZMod.card]
  rw [← hd,← card_product]
  apply card_le_card_of_injOn (fun wd => s.shift wd.1 a wd.2)
  · exact fun _ h => s.shift_preserve hN a ha (mem_filter.mp (mem_product.mp h).1).1 _
  · intro b hb r hr he
    exact s.shift_unique hN hv (mem_filter.mp (mem_product.mp hb).1).2
      (mem_filter.mp (mem_product.mp hr).1).2 he

end Erdos749.Tagged.Scheme
