import Erdos749.QuintFares

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

variable {X Y S T A : V} {n i : ℕ} {a : Coin} {δ ε : ℝ} {B : Finset V}

lemma wt_tail (a : Coin) (X Y : V) :
    wt a (X ∪ Y) = wt a X * wt a (tail X Y) := by
  rw [← tail_add]
  exact prod_union (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h)

def gram (a : Coin) (S X Y : V) := psi a S (wick a X * wick a Y)

lemma gram_bound (h : Control a δ ε) (hx : X ∈ five S) (hy : Y ∈ five S) (hne : X ≠ Y) :
    |gram a S X Y| * charge δ Y ≤ wt a X * (bills a δ X Y + surcharge a δ X Y) := by
  obtain ⟨h₁,h₂⟩ := mem_five.mp hx
  obtain ⟨h₃,h₄⟩ := mem_five.mp hy
  have hc : (X ∪ Y).card ≤ 10 := (card_union_le X Y).trans (by omega)
  rw [gram,different a h₁ h₃ hne hc,abs_mul,abs_of_nonneg (wt_pos a _),wt_tail,
    mul_right_comm _ _ (charge δ Y),mul_assoc (wt a X),mul_assoc (wt a X)]
  apply mul_le_mul_of_nonneg_left _ (wt_pos a X)
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (pay_pos h X Y)).trans
  rw [mul_add]
  apply add_le_add (balance h h₂ h₄)
  unfold surcharge
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (bargain_bound _ _ _))
    (pay_pos h X Y)

lemma dominate (h : Control a δ ε) (hx : X ∈ five S) :
    ∑ Y ∈ (five S).erase X, |gram a S X Y| * charge δ Y ≤
      gram a S X X * charge δ X := by
  apply (sum_le_sum fun Y hy =>
    gram_bound h hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm).trans
  obtain ⟨h₁,h₂⟩ := mem_five.mp hx
  rw [← Finset.mul_sum,gram,diagonal a h₁ h₂,variance]
  by_cases g : wt a X = 0
  · simp [g]
  rw [mul_assoc,mul_comm (blank a X)]
  rw [sum_add_distrib]
  have hb (Y) (hY : Y ∈ (five S).erase X) := (mem_five.mp (mem_erase.mp hY).2).2
  exact mul_le_mul_of_nonneg_left
    ((add_le_add_right (tiny_fines h h₂ g hb) _).trans (bill_bound h h₂ g hb)) (wt_pos a X)

lemma schur_piece {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (x y k : ℝ) :
    0 ≤ (|k| *v*(x^2/u)+x*y*k) + (|k| *u*(y^2/v)+y*x*k) := by
  rw [show (|k| *v*(x^2/u)+x*y*k) + (|k| *u*(y^2/v)+y*x*k) =
      (|k| *((v*x)^2+(u*y)^2)+2*x*y*k*(u*v))/(u*v) by field_simp;ring]
  rcases le_total 0 k with hk|hk
  · rw [abs_of_nonneg hk]
    exact div_nonneg (by nlinarith only [mul_nonneg hk (sq_nonneg (v*x+u*y))])
      (mul_pos hu hv).le
  · rw [abs_of_nonpos hk]
    exact div_nonneg (by nlinarith only [mul_nonneg (neg_nonneg.mpr hk) (sq_nonneg (v*x-u*y))])
      (mul_pos hu hv).le

lemma schur {ι : Type} [DecidableEq ι] (s : Finset ι) (K : ι → ι → ℝ) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hs : ∀ i j, K i j = K j i)
    (hd : ∀ i ∈ s, ∑ j ∈ s.erase i, |K i j| * w j ≤ K i i * w i) (b : ι → ℝ) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, b i * b j * K i j := by
  let f := fun i j => if j = i then 0 else |K i j| *w j*(b i ^ 2/w i)+b i*b j*K i j
  have ht : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, f i j := by
    have hg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i j + f j i) := by
      refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
      by_cases h : j = i
      · simp [h,f]
      rw [show f i j = _ from ite_eq_right h,show f j i = _ from ite_eq_right (Ne.symm h),hs j i]
      exact schur_piece (hw i) (hw j) (b i) (b j) (K i j)
    simp only [sum_add_distrib] at hg
    conv_rhs at hg => rhs;rw [sum_comm]
    linarith
  apply ht.trans
  refine sum_le_sum fun i hi => ?_
  rw [← sum_erase_add _ _ hi,← sum_erase_add s (fun j => b i * b j * K i j) hi]
  have hg (j) (hj : j ∈ s.erase i) :
      f i j = |K i j| *w j*(b i^2/w i)+b i*b j*K i j := ite_eq_right (mem_erase.mp hj).1
  rw [show f i i = 0 from ite_eq_left rfl,add_zero,sum_congr rfl hg,sum_add_distrib,
    ← Finset.sum_mul,add_comm]
  apply add_le_add_right
  convert mul_le_mul_of_nonneg_right (hd i hi) (div_nonneg (sq_nonneg (b i)) (hw i).le) using 1
  field_simp [(hw i).ne']


lemma psd (h : Control a δ ε) (S : V) (b : M) : 0 ≤ psi a S (fsum a S b ^ 2) := by
  have he : psi a S (fsum a S b ^ 2) =
      ∑ X ∈ five S, ∑ Y ∈ five S, b X * b Y * gram a S X Y := by
    rw [sq,fsum,Finset.sum_mul,map_sum]
    refine sum_congr rfl fun X _ => ?_
    rw [Finset.mul_sum,map_sum]
    refine sum_congr rfl fun Y _ => ?_
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,smul_eq_mul,gram]
  rw [he]
  exact schur _ _ _ (fun X => h.pos.trans_le (weights h X).1)
    (fun X Y => by rw [gram,gram,mul_comm]) (fun _ hx => dominate h hx) b

theorem square_five (h : Control a δ ε) {P : M} (hp : Exposure.Polynomial 5 n P) :
    0 ≤ psi a (range n) (P^2) := by
  obtain ⟨b,hb⟩ := basis a hp
  have he : psi a (range n) (P^2) = psi a (range n) (fsum a (range n) b ^ 2) := by
    apply cong
    intro F hF
    simp only [Pi.pow_apply,hb _ hF]
  rw [he]
  exact psd h _ b

end Erdos749.Moment.Quint
