import Erdos749.ExposureDraw

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! A one-sided channel transports an exponentially tilted product
measure back to the original product measure. Its kernel is affine
in the thinning or augmentation parameter, independently per vertex. -/

def mass (b : Coin) (S : Bits) := ∑ i ∈ S, b.p i
def factor (hi : Bool) (t : ℝ) : ℝ := if hi then (1-t)⁻¹ else 1-t
def turn (hi : Bool) (p t : ℝ) (x : Bool) : ℝ :=
  if hi then (if x then 1-t*(1-p) else 0) else (if x then 1 else t*p)
def lit (p : ℝ) (x : Bool) := if x then p else 1-p

variable {b : Coin} {S F Y : Bits} {t : ℝ} (hi : Bool)

lemma turn_range (ht : t ∈ Set.Icc (0:ℝ) 1) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (x) :
    0 ≤ turn hi p t x ∧ turn hi p t x ≤ 1 := by
  obtain ⟨hl,hu⟩ := ht
  have he := mul_nonneg hl (sub_nonneg.mpr hp')
  have hf := mul_le_of_le_one_left hp hu
  cases hi <;> cases x <;> simp only [turn,Bool.false_eq_true,ite_true,ite_false] <;> constructor
    <;> nlinarith

def channel (b : Coin) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (F : Bits) : Coin where
  p i := turn hi (b.p i) t (decide (i ∈ F))
  pos i := (turn_range hi ht (b.pos i) (b.bound i) _).1
  bound i := (turn_range hi ht (b.pos i) (b.bound i) _).2

lemma one_bit (p : ℝ) (y) (ht : t < 1) :
    p * factor hi t * lit (turn hi p t true) y + (1-p)*lit (turn hi p t false) y =
      (1+p*(factor hi t-1)) * lit p y := by
  have he := (sub_pos.mpr ht).ne'
  cases hi <;> cases y <;> simp only [turn,factor,lit,ite_true,Bool.false_eq_true,ite_false]
    <;> field_simp <;> ring

lemma prod_split (hf : F ⊆ S) (f : ℕ → Bool → ℝ) :
    (∏ i ∈ S, f i (decide (i ∈ F))) = (∏ i ∈ F, f i true) * ∏ i ∈ S \ F, f i false := by
  rw [← prod_sdiff hf,mul_comm]
  congr 1
  · exact prod_congr rfl fun _ h => by simp [h]
  · exact prod_congr rfl fun _ h => by simp [(mem_sdiff.mp h).2]

lemma wt_eq (b : Coin) (hf : F ⊆ S) :
    b.wt S F = ∏ i ∈ S, lit (b.p i) (decide (i ∈ F)) := by
  rw [prod_split hf (fun i => lit (b.p i))]
  rfl

def normal (b : Coin) (S : Bits) (t : ℝ) := ∏ i ∈ S, (1+b.p i*(factor hi t-1))

lemma transport_point (b : Coin) (hy : Y ⊆ S) (ht : t ∈ Set.Icc (0:ℝ) 1) (ht' : t < 1) :
    ∑ F ∈ S.powerset, b.wt S F * (factor hi t)^F.card * (channel hi b t ht F).wt S Y =
      normal hi b S t * b.wt S Y := by
  let f (i) (x) := lit (turn hi (b.p i) t x) (decide (i ∈ Y))
  rw [normal,wt_eq _ hy,← prod_mul_distrib]
  simp_rw [← one_bit hi _ _ ht']
  rw [prod_add]
  refine sum_congr rfl fun F hF => ?_
  have hf := mem_powerset.mp hF
  rw [wt_eq _ hy]
  change b.wt S F * _ * (∏ i ∈ S, f i (decide (i ∈ F))) = _
  rw [prod_split hf f,Coin.wt,prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,prod_const]
  unfold f
  ring

lemma transport (b : Coin) (S : Bits) (ht : t ∈ Set.Icc (0:ℝ) 1) (ht' : t < 1)
    (f : Bits → ℝ) :
    b.E S (fun F => (factor hi t)^F.card * (channel hi b t ht F).E S f) =
      normal hi b S t * b.E S f := by
  simp only [Coin.E,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun Y hY => ?_
  rw [← mul_assoc,← transport_point hi b (mem_powerset.mp hY) ht ht',Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end Erdos749.Moment.Exposure
