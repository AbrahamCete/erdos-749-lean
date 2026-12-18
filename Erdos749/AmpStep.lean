import Erdos749.AmpClock

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Amp

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {K t J : ℕ} {V : Finset ℕ} {f : ℕ → ℕ}

/-! The representation cap is linear, not quadratic, in the number
of layers. At any sum target only a bounded window can interact with
a specified layer. -/

variable {C : Ink → Finset ℕ}

structure safe (D : Set ℕ) (C : Ink → Finset ℕ) (b K : ℕ) : Prop where
  sidon : ∀ i ∈ inks K, ∀ n : ℕ, ways (C i) (C i) n ≤ 2
  cap : ∀ n : ℕ, ways (pool K C) (pool K C) n ≤ 64*K+40
  cost : expense D (pool K C) b K

structure achieved (D : Set ℕ) (C : Ink → Finset ℕ) (b K t : ℕ) : Prop
    extends safe D C b K where
  loc : pool K C ⊆ range ((K+6)*t^4)
  miss : (holes (pool K C) ((K+6)*t^4)).card ≤ 1541*t^4

lemma fresh (ht : 8 ≤ t) (hs : safe D C b K)
    (he : pool K C ⊆ range (t^2/8))
    (hf : Fourth.seed F (t^4/8+1) (t^2/8))
    (hz : t^2 < 16*F.card) (hm : compatible D F (b*t)) :
    achieved D (paint C F (t^4)) b K t := by
  have ht' : 64 ≤ t^2 := by nlinarith
  have hh : t^2 ≤ t^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have hq : 0 < t^4 := by omega
  have hl := hf.loc.trans (range_mono (by omega : t^4/8+1 ≤ t^4))
  have hd : t^4 ≤ 512*(support F).card := by
    have hu := Nat.pow_le_pow_left hz.le 2
    rw [← pow_mul,mul_pow] at hu
    norm_num at hu
    have := support_gain hf.sidon
    omega
  have hp := he.trans (range_mono (by omega : t^2/8 ≤ t^4))
  have hw (a) (ha : a ∈ packet F (t^4) K) := packet_span hq hl hd ha
  refine ⟨⟨?_,?_,next_expense hs.sidon he hm hs.cost⟩,?_,?_⟩
  · intro i hi
    have := start_ge F (t^4) i
    exact Fourth.join ((ink_sub hi).trans he) hf.loc (by omega) (by omega)
      (hs.sidon i hi) hf.sidon hf.gap
  · rw [pool_paint]
    have hc (n : ℕ) : ways (pool K C) F n < 2 := Nat.lt_succ_of_le (Fourth.cross he hf.gap n)
    exact ways_separated (by omega : 64*K+2*(10*2) ≤ 64*K+40)
      hp (fun a ha => (hw a ha).1) hs.cap
      (packet_self hq hl hd (k := 1) hf.sidon K) (packet_mixed hq hl hd hp hc K)
  · rw [pool_paint]
    exact union_subset (hp.trans (range_mono (Nat.le_mul_of_pos_left _ (by omega))))
      (fun a ha => mem_range.mpr (hw a ha).2)
  · rw [pool_paint]
    exact (holes_mono subset_union_right _).trans (packet_holes hq hl hd K)

lemma warm (ht : 8 ≤ t) (hs : safe D C b K)
    (he : pool K C ⊆ range (t^2/8)) (hd : ∀ n : ℕ, sumRep D n ≤ 4*b^2) :
    ∃ C' : Ink → Finset ℕ, (∀ i, C i ⊆ C' i) ∧ achieved D C' b K t := by
  obtain ⟨F,hf,hz,hm⟩ := Fourth.sample (k := b*t) ht hd
    (by nlinarith only [Nat.zero_le (b*t)])
  exact ⟨_,fun _ => subset_union_left,fresh ht hs he hf hz hm⟩

end Erdos749.Trap.Amp
