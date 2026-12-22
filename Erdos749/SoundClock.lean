import Erdos749.SoundCalendar

/-! Every actual period is within a factor two of its nominal period.
The deficit of the multiplicative unit group is paid once, including
the last place, not once per step. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}

namespace Production
variable {P : Production e R c}


def unitAt (P : Production e R c) (i v : ℕ) :=
  (P.row i).size (min v (P.row i).h) (v-(P.row i).h)

lemma ok_unit (hi : i < P.N) :
    ∃ j ≤ P.N, ∃ w, P.unitAt i v = (P.G.B j).n * R * 2^w ∧
      P.stamp i v = (P.G.B j).height + w := by
  by_cases hv : v < (P.row i).h
  · refine ⟨i,hi.le,v,?_,rfl⟩
    rw [unitAt,Key.size,min_eq_left hv.le,span_partial hv,
      Nat.sub_eq_zero_of_le hv.le,pow_zero,mul_one,Key.ℓ,P.old hi]
  refine ⟨i+1,hi,v-(P.row i).h,?_,?_⟩
  · rw [unitAt,Key.size,min_eq_right (not_lt.mp hv),
      show span (P.row i).h (P.row i).h = (P.row i).s from span_full _,
      (P.row i).multiplier,P.new hi]
  rw [P.leap hi,stamp]
  omega

lemma scale_unit (hi : i < P.N) (v : ℕ) :
    R * 2^P.stamp i v ≤ 2*P.unitAt i v ∧ P.unitAt i v ≤ R * 2^P.stamp i v := by
  obtain ⟨j,hj,w,hu,hs⟩ := ok_unit (v:=v) hi
  rw [hu,hs,pow_add,← mul_assoc,mul_comm (P.G.B j).n]
  constructor
  · calc
      _ ≤ R * (2*(P.G.B j).n) * 2^w :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (P.G.lower hj))
      _ = _ := by ring
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (P.G.B j).upper)

lemma scene_range (hi : i < P.N) (hx : x ∈ P.scene i v) :
    4 * (R * 2^P.stamp i v) ≤ x ∧ x < 65 * (R * 2^P.stamp i v) := by
  obtain ⟨hl,hu⟩ := scale_unit hi v
  obtain ⟨h₁,h₂⟩ := Key.slip_range hx
  change 8*P.unitAt i v ≤ x at h₁
  change x < 65*P.unitAt i v at h₂
  omega

lemma past_range (hi : i < P.N) (hv : v ∈ (P.row i).levels)
    (hy : y ∈ P.Past i v) : y < 65 * (R * 2^P.stamp i v) := by
  have hh : ∃ j < P.N, ∃ w, y ∈ P.scene j w ∧ P.stamp j w ≤ P.stamp i v := by
    rcases mem_union.mp hy with hy|hy
    · obtain ⟨w,hw,hy⟩ := mem_biUnion.mp hy
      exact ⟨i,hi,w,hy,Nat.add_le_add_left (mem_filter.mp hw).2 _⟩
    obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
    obtain ⟨w,hw,hy⟩ := mem_biUnion.mp hy
    have hu := mem_range.mp hj
    exact ⟨j,hu.trans hi,w,hy,(ordered (hu.trans hi) hw hi hv hu).le⟩
  obtain ⟨j,hj,w,hy,hw⟩ := hh
  exact (scene_range hj hy).2.trans_le (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) hw)))

def zone (R t : ℕ) := Icc (Nat.log 2 (t/R)-8) (Nat.log 2 (t/R))

lemma zone_size (R t : ℕ) : #(zone R t) ≤ 9 := by rw [zone,Nat.card_Icc]; omega

lemma in_zone (hi : i < P.N) (hv : v ∈ (P.row i).levels)
    (hx : PairAt (P.scene i v) (P.Past i v) t x) : P.stamp i v ∈ zone R t := by
  obtain ⟨hx,y,hy,rfl⟩ := hx
  obtain ⟨hl,hu⟩ := scene_range hi hx
  have hh := past_range hi hv hy
  have hd : 2^P.stamp i v ≤ (x+y)/R := by
    rw [Nat.le_div_iff_mul_le P.gate.pos,mul_comm]; omega
  have he : (x+y)/R < 2^(P.stamp i v+8) := by
    rw [Nat.div_lt_iff_lt_mul P.gate.pos,mul_comm,pow_add,← mul_assoc]; omega
  have hn := lt_of_lt_of_le (Nat.two_pow_pos _) hd
  rw [zone,mem_Icc]
  exact ⟨by have := Nat.log_lt_of_lt_pow hn.ne' he; omega,Nat.le_log_of_pow_le (by decide) hd⟩

end Production

end Erdos749.Sound
