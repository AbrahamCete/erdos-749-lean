import Erdos749.ReedBarn

/-! The two large factors and the two-to-one map of ordered products
cost only eight times the square of the full degree. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {B s : Bed} {j d m : ℕ} {x : Twin} {L : Finset Twin}

lemma ore_value (hB : Clean B) (h : 2*weight s+64 ≤ d) :
    (2:ℝ)^d ≤ 2^weight s * ((2*d : ℝ) * #(ore B (d-weight s))) := by
  have hh : 2^(d-weight s) ≤ 2*d*#(ore B (d-weight s)) := by
    have hu := ore_rich hB (show 64 ≤ d-weight s by omega)
    have hv : (d-weight s)*#(ore B (d-weight s)) ≤ d*#(ore B (d-weight s)) :=
      Nat.mul_le_mul_right _ (Nat.sub_le ..)
    rw [mul_assoc] at hu ⊢
    omega
  have he : (2:ℝ)^d = 2^weight s * 2^(d-weight s) := by
    rw [← pow_add,Nat.add_sub_of_le (by omega)]
  rw [he]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by positivity)

lemma tops_value (hB : Clean B) (h : Layer B j 0 0 x) (ht : ripeAt j d) :
    (2:ℝ)^(d+d) * worth x ≤ 4 * (d:ℝ)^2 * #(tops B d x) := by
  have hh := h.left.total
  have hk := h.right.total
  unfold ripeAt at ht
  have hs := ore_value hB (show 2*weight x.1+64 ≤ d by omega)
  have ht := ore_value hB (show 2*weight x.2+64 ≤ d by omega)
  rw [worth,tops,card_product,Nat.cast_mul,pow_add,pow_add,← mul_div_assoc,mul_one,
    div_le_iff₀ (by positivity)]
  refine (mul_le_mul hs ht (pow_pos (by norm_num : (0:ℝ) < 2) d).le
    ((pow_pos (by norm_num : (0:ℝ) < 2) d).le.trans hs)).trans (le_of_eq ?_)
  ring

lemma count_batches (hB : Clean B) (h : ∀ x ∈ L, Layer B j 0 0 x) (ht : ripeAt j d)
    (hl : 2^(1884*j) ≤ mass L) :
    2^(d+d+1884*j) ≤ 4*d^2*#(L.sigma (tops B d)) := by
  suffices hh : (2:ℝ)^(d+d+1884*j) ≤ 4*(d:ℝ)^2 * #(L.sigma (tops B d)) by
    exact_mod_cast hh
  rw [pow_add,card_sigma,Nat.cast_sum,mul_sum]
  refine (mul_le_mul_of_nonneg_left hl (by positivity)).trans ?_
  unfold mass
  rw [mul_sum]
  exact sum_le_sum fun x hx => tops_value hB (h x hx) ht

variable {R : Type*} [CommRing R] [Fintype R] {E : Word →+* R} {f : Word}

theorem bulk (D : Station E f) (hB : Clean B) (hE : Safe E B) (ht : ripeAt j d)
    (hd : d+d ≤ f.natDegree) :
    2^(d+d+1884*j) ≤ 8*d^2*#(stock E (barn B j d)) := by
  obtain ⟨L,hl,hh⟩ := garden hB j
  refine (count_batches hB hl ht hh).trans ?_
  refine (Nat.mul_le_mul_left _ (barn_stored D hE hl ht hd)).trans (le_of_eq ?_)
  ring

theorem discount (D : Station E f) (hB : Clean B) (hE : Safe E B) (ht : ripeAt j d)
    (hd : d = f.natDegree / 2) (hm : d ≤ 2^m) :
    Fintype.card R * 2^(1884*j) ≤ 2^(m+m+4)*#(stock E (barn B j d)) := by
  rw [D.volume,← pow_add]
  have hi := bulk D hB hE ht (by omega)
  calc
    _ ≤ 2^(d+d+1884*j+1) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 2^((d+d)+1884*j)*2 := pow_succ _ _
    _ ≤ 8*d^2*#(stock E (barn B j d))*2 := Nat.mul_le_mul_right _ hi
    _ ≤ 8*(2^m)^2*#(stock E (barn B j d))*2 := by gcongr
    _ = _ := by rw [pow_add _ _ 4,pow_add,sq]; ring

end Erdos749.Reed
