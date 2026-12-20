import Erdos749.PrismLanes
import Erdos749.PrismTarget

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Prism

/-! The diagonal is rare as a fraction of all targets, but is a
real obstruction to shaving the last unit from an odd cap. Use a
periodic intensity with a uniform *upper* bound on all targets and a
much lower intensity wherever a diagonal vertex is possible. -/

variable {a ε r u : ℝ} {b : Coin}

lemma vanishing_div {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {L : ℕ} (hL : 0 < L) :
    Tendsto (fun n => f (n/L)) atTop (𝓝 0) := by
  apply hf.comp
  exact tendsto_atTop.2 fun i => (eventually_ge_atTop (i*L)).mono fun _ hn =>
    (Nat.le_div_iff_mul_le hL).mpr hn

lemma center_price (b : Coin) (n) :
    0 ≤ center (b.prob n) n ∧ center (b.prob n) n ≤ b.p (n/2) := by
  unfold center Coin.prob
  split
  · exact ⟨mul_nonneg (b.pos _) (b.pos _),mul_le_of_le_one_right (b.pos _) (b.bound _)⟩
  exact ⟨le_rfl,b.pos _⟩

lemma pulse_size (L x) (S) : 0 ≤ pulse L S x ∧ pulse L S x ≤ central (x/L) := by
  rw [pulse_eq]
  have := central_pos (x/L)
  split <;> constructor <;> linarith

def rayCoin (L : ℕ) (S : Finset ℕ) (hr : r ∈ Set.Icc (0:ℝ) 1) : Coin where
  p x := r*pulse L S x
  pos x := mul_nonneg hr.1 (pulse_size L x S).1
  bound x := (mul_le_of_le_one_right hr.1 ((pulse_size L x S).2.trans (central_le _))).trans hr.2

structure Pattern (u r : ℝ) (s : Tile a ε) (b : Coin) : Prop where
  upos : 0 < u
  scale : r^2 = 2*u / s.U
  price : ∀ n, b.p n = r*pulse s.L s.S n
  diagonal : a*u ≤ 1/2

namespace Pattern
variable {s : Tile a ε} (h : Pattern u r s b)

include h

lemma amount (n) :
    2*b.total n + center (b.prob n) n = 2*u/s.U * (tracks s.L s.S n).card := by
  have he (i) (hi : i ≤ n) : b.prob n (n-i) = b.prob n i := by
    rw [Coin.prob,Coin.prob,Nat.sub_sub_self hi,mul_comm]
  unfold Coin.total
  rw [← halve n _ he,← tally s.size,← h.scale,Finset.mul_sum]
  exact sum_congr rfl fun i _ => by rw [Coin.prob,h.price,h.price]; ring

lemma bounded (hr : 0 ≤ r) (n) : b.p n ≤ r := by
  rw [h.price]
  exact mul_le_of_le_one_right hr ((pulse_size _ _ _).2.trans (central_le _))

lemma vanishes (hr : 0 ≤ r) : Tendsto b.p atTop (𝓝 0) := by
  have ht := (vanishing_div central_zero s.Lpos).const_mul r
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht b.pos
    fun n => by rw [h.price]; exact mul_le_mul_of_nonneg_left (pulse_size _ _ _).2 hr

lemma shield : Protected b u := by
  have hU : 0 < (s.U:ℝ) := by exact_mod_cast s.Upos
  have h₀ := h.upos
  have hu : 0 < 2*u/s.U := by positivity
  constructor
  · intro n
    have hh := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr
      ((tracks_le s.size n).trans (s.all _))) hu.le
    rw [div_mul_cancel₀ _ hU.ne'] at hh
    linarith only [hh,h.amount n,(center_price b n).1]
  intro i hi
  have hh : i%s.L ∈ s.S := by
    by_contra ht
    rw [h.price,pulse_eq,ite_eq_right ht,mul_zero] at hi
    contradiction
  have ha := s.special _ hh 0 (by decide)
  rw [add_zero,← wide_mod] at ha
  have he : (2*(i%s.L))%s.L = (2*i)%s.L := by simp
  rw [he,wide_mod] at ha
  have ht := mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (tracks_le s.size (2*i))).trans ha) hu.le
  rw [← mul_assoc,mul_right_comm,div_mul_cancel₀ _ hU.ne'] at ht
  linarith only [ht,h.amount (2*i),(center_price b (2*i)).1,h.diagonal]

end Pattern

end Erdos749.Moment.Prism
