import Erdos749.MarkedParseval

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Cubic
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Marked

/-! Geometric taper, with an explicit tail bound. All sums in this
argument are finite. The cutoff is the square of the effective scale. -/

variable {f g : Seq} {L h M : ℕ} {r : ℝ}

def taper (r : ℝ) (L : ℕ) (f : Seq) : Seq :=
  fun i => if i < L then r^i * f i else 0

lemma cut_taper (r L f) : Cuts L (taper r L f) := fun _ h => ite_eq_right (not_lt.mpr h)

lemma tapered (f : Seq) (r : ℝ) {n : ℕ} (hn : n < L) :
    (taper r L f ⋆₀ taper r L f) n = r^n * (f ⋆₀ f) n := by
  rw [via_range,via_range,Finset.mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  simp only [taper,ite_eq_left (show i < L by omega),ite_eq_left (show n-i < L by omega)]
  have he : r^i * r^(n-i) = r^n := by rw [← pow_add,Nat.add_sub_of_le (by omega)]
  linear_combination f i * f (n-i) * he

lemma taper_range (hf : ∀ i, 0 ≤ f i) (hr : 0 ≤ r) (L n : ℕ) :
    0 ≤ (taper r L f ⋆₀ taper r L f) n ∧
    (taper r L f ⋆₀ taper r L f) n ≤ r^n * (f ⋆₀ f) n := by
  have hh (i) : 0 ≤ taper r L f i ∧ taper r L f i ≤ r^i * f i := by
    have := hf i
    unfold taper
    split <;> constructor <;> first | exact le_rfl | positivity
  rw [via_range,via_range,Finset.mul_sum]
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hh i).1 (hh _).1,sum_le_sum fun i hi => ?_⟩
  have he : r^i * r^(n-i) = r^n := by
    rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]
  refine (mul_le_mul (hh i).2 (hh (n-i)).2 (hh _).1 ((hh _).1.trans (hh _).2)).trans_eq ?_
  linear_combination f i * f (n-i) * he

lemma taper_tail {C : ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf' : ∀ n, (f ⋆₀ f) n ≤ C) (hg' : ∀ n, (g ⋆₀ g) n ≤ C)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (he : r^h = 1/2) (hL : L = h*h) :
    let a := taper r L f
    let b := taper r L g
    ∑ i ∈ range L, ((a ⋆₀ a) (L+i) - (b ⋆₀ b) (L+i))^2 ≤ C^2 := by
  have hp (i) : r^(L+i) ≤ (2^h : ℝ)⁻¹ := by
    have hx : r^L = (2^h : ℝ)⁻¹ := by rw [hL,pow_mul,he,one_div,inv_pow]
    exact (pow_le_pow_of_le_one hr hr' (Nat.le_add_right L i)).trans_eq hx
  have hc : 0 ≤ C :=
    (mul_nonneg (hf 0) (hf 0)).trans (by simpa [via_range] using hf' 0)
  dsimp
  calc
    _ ≤ ∑ _ ∈ range L, ((2^h : ℝ)⁻¹ * C)^2 := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨ha,ha'⟩ := taper_range hf hr L (L+i)
      obtain ⟨hb,hb'⟩ := taper_range hg hr L (L+i)
      have hh := ha'.trans (mul_le_mul_of_nonneg_left (hf' _) (pow_nonneg hr _))
      have hi := hb'.trans (mul_le_mul_of_nonneg_left (hg' _) (pow_nonneg hr _))
      apply sq_le_sq.mpr
      rw [abs_of_nonneg (by positivity : 0 ≤ (2^h : ℝ)⁻¹ * C),abs_le]
      constructor <;> linarith only [ha,hb,hh,hi,mul_le_mul_of_nonneg_right (hp i) hc]
    _ ≤ C^2 := by
      rw [sum_const,card_range,nsmul_eq_mul,hL,Nat.cast_mul,mul_pow,← mul_assoc,← sq,
        ← mul_pow]
      apply mul_le_of_le_one_left (sq_nonneg _)
      refine pow_le_one₀ (by positivity) ?_
      rw [← div_eq_mul_inv,div_le_one (by positivity)]
      exact_mod_cast (Nat.lt_two_pow_self (n := h)).le

lemma mass_eq (f : Seq) (L) :
    (∑ i ∈ range L, f i)^2 = ∑ n ∈ range (2*L),
      ∑ p ∈ (range L ×ˢ range L) with p.1 + p.2 = n, f p.1*f p.2 := by
  rw [sq,Finset.sum_mul_sum,← sum_product']
  symm
  exact sum_fiberwise_of_maps_to (g := fun p : ℕ × ℕ => p.1+p.2)
    (by simp only [mem_product,mem_range]; omega) _

lemma first_mass (hf : ∀ i, 0 ≤ f i) (L) :
    ∑ n ∈ range L, (f ⋆₀ f) n ≤ (∑ i ∈ range L, f i)^2 := by
  rw [mass_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (range_mono (show L ≤ 2*L by omega)) fun _ _ _ =>
      sum_nonneg fun _ _ => mul_nonneg (hf _) (hf _))
  refine le_of_eq (sum_congr rfl fun n hn => ?_)
  rw [conv]
  congr 1
  ext p
  have := mem_range.mp hn
  simp only [mem_antidiagonal,mem_filter,mem_product,mem_range]
  omega

lemma mass_bound (hf : ∀ i, 0 ≤ f i) {C : ℝ} (hc : ∀ n, (f ⋆₀ f) n ≤ C) (L) :
    (∑ i ∈ range L, f i)^2 ≤ 2*(L:ℝ)*C := by
  rw [mass_eq]
  have hi (n) : (∑ p ∈ (range L ×ˢ range L) with p.1+p.2=n, f p.1*f p.2) ≤ C := by
    refine le_trans ?_ (hc n)
    exact sum_le_sum_of_subset_of_nonneg
      (fun p hp => mem_antidiagonal.mpr (mem_filter.mp hp).2)
      fun _ _ _ => mul_nonneg (hf _) (hf _)
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat] using
    sum_le_sum (s := range (2*L)) fun n _ => hi n

lemma lower_energy (f : Seq) (hr : 0 ≤ r) (hr' : r ≤ 1) (he : r^h = 1/2)
    (hh : h ≤ L) (hm : h ≤ M) :
    en h f ≤ 4 * en M (taper r L f) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg
    (range_mono hm) (f := fun i => (taper r L f i)^2) fun _ _ _ => sq_nonneg _) (by norm_num))
  rw [Finset.mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [taper,ite_eq_left (show i < L by omega),mul_pow]
  have hp := pow_le_pow_of_le_one hr hr' hi'.le
  rw [he] at hp
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hp 2) (sq_nonneg (f i))]

lemma upper_energy (f : Seq) (hr : 0 ≤ r) (hr' : r ≤ 1) (M L) :
    en M (taper r L f) ≤ en M f := by
  refine sum_le_sum fun i _ => ?_
  unfold taper
  split
  · rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (pow_nonneg hr _) (pow_le_one₀ hr hr'))
  · simp [sq_nonneg]

lemma central_energy (m : ℕ) : en (2^m) central ≤ (m:ℝ) + 1 := by
  induction m with
  | zero => norm_num [en,central]
  | succ m ih =>
    have hh : (2:ℝ)^m * ∑ i ∈ range (2^m), central (2^m+i)^2 ≤ (2:ℝ)^m := by
      rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _ ∈ range (2^m), (1:ℝ) := by
          refine sum_le_sum fun i _ => ?_
          refine le_trans ?_ (central_sq (2^m+i))
          push_cast
          gcongr
          linarith [Nat.cast_nonneg (α := ℝ) i]
        _ = _ := by simp
    rw [en,pow_succ,mul_two,sum_range_add,Nat.cast_succ]
    have hi := le_of_mul_le_mul_left (hh.trans_eq (mul_one _).symm)
      (by positivity : 0 < (2:ℝ)^m)
    exact add_le_add ih hi

end Erdos749.Moment.Marked
