import Erdos749.BasaltAverage
import Erdos749.BasaltRange

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

def saving (W : Survey F w) (i : ℕ) :=
  log ((F.card:ℝ)/(F.image (W.read i)).card) / log 2

/-- Linear rather than quadratic in log C; no nesting, carry
consistency or common choice of coordinates between scales. -/
theorem projection (h : height F ≤ C) (W : Survey F w) (m : ℕ) :
    ∑ i ∈ range m, saving W i/2^i ≤ (w:ℝ)*Nat.log 2 C+28 := by
  rcases F.eq_empty_or_nonempty with he|he
  · have hz (i : ℕ) : saving W i = 0 := by
      rw [saving,card_eq_zero.mpr he,Nat.cast_zero,zero_div,log_zero,zero_div]
    simp only [hz,zero_div,sum_const_zero]
    positivity
  have hf := card_pos.mpr he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (F.card:ℝ))
  rw [mul_sum]
  apply le_trans _ (entropy W h m)
  unfold expense
  rw [sum_comm (s:=F)]
  apply sum_le_sum
  intro i _
  rw [← sum_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (quotient_bound F (W.read i)) (by positivity)

def survey {p : ℕ → ℕ → ℕ} (h : ∀ i, ∃ U, Palette F (p i) U ∧ U.card ≤ 4^(2^i)) :
    Survey F 4 where
  pos := by decide
  upper := le_rfl
  read := p
  alphabet i := by
    obtain ⟨U,hu,hc⟩ := h i
    refine ⟨_,direction hu,card_image_le.trans ?_⟩
    rw [card_product]
    exact (Nat.mul_le_mul hc hc).trans_eq (by
      rw [← pow_add,show 4=2^2 by rfl,← pow_mul]
      congr 1;omega)

theorem linear (h : height F ≤ C) (W : Tower F) (m : ℕ) :
    ∑ i ∈ range m, lost W i/2^i ≤ 4*(Nat.log 2 C:ℝ)+28 := by
  simpa only [Nat.cast_ofNat,saving,lost,labels,survey] using projection h (survey W.hide) m

theorem uniform {p : ℕ → ℕ → ℕ} (h : height F ≤ C)
    (hp : ∀ i, ∃ Y, Stencil F (p i) Y ∧ Y.card ≤ 4^(2^i)) (m : ℕ) :
    ∑ i ∈ range m, log ((F.card:ℝ)/(F.image (p i)).card)/log 2/2^i ≤
      2*(Nat.log 2 C:ℝ)+28 := by
  let W : Survey F 2 :=
    ⟨by decide,by decide,p,fun i => by rw [pow_mul];exact hp i⟩
  simpa only [Nat.cast_ofNat,saving,W] using projection h W m

end Erdos749.Basalt
