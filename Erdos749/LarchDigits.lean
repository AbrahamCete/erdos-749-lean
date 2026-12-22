import Erdos749.LarchGrid

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Larch
open Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Each nonzero digit chooses an octave and a mantissa. Adjacent
digits are separated by an unused position, not by a whole octave. -/

def stock (r d k : ℕ) := (range (2^k)).filter (· ∈ marks (fun _ => r) d)

@[simp] lemma mem_stock :
    v ∈ stock r d k ↔ v < 2^k ∧ v ∈ marks (fun _ => r) d := by simp [stock]

lemma digit_band (hu : 2^r ≤ u) (hv : u < 2*2^r) : band u = r := by
  have hp := lt_of_lt_of_le (by positivity : 0 < 2^r) hu
  exact le_antisymm (Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hp.ne'
    (by rw [pow_succ',mul_comm 2]; omega))) (Nat.le_log_of_pow_le (by decide) hu)

lemma digit (hj : k+r+1 ≤ i) (hu : 2^r ≤ u) (hv : u < 2*2^r)
    (hx : x ∈ stock r d k) :
    let a := u*2^(i-r)
    band (a+x) = i ∧ (a+x)/2^(i-r) = u ∧ a+x ∈ marks (fun _ => r) (d+1) := by
  obtain ⟨hl,hm⟩ := mem_stock.mp hx
  have hp := lt_of_lt_of_le (by positivity : 0 < 2^r) hu
  have h₁ : 2^k * 2 ≤ 2^(i-r) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he (v : ℕ) (h : v < 2^(i-r)) :
      band (u*2^(i-r)+v) = i := by
    rw [band_block hp.ne' h,digit_band hu hv]
    omega
  have hb : band (u*2^(i-r)) = i := by simpa using he 0 (by positivity)
  have hq : mesh (fun _ => r) (u*2^(i-r)) = 2^(i-r) := by rw [mesh,hb]
  refine ⟨he _ (by omega),Nat.div_eq_of_lt_le (Nat.le_add_right ..) ?_,?_⟩
  · rw [add_mul,one_mul]; omega
  · apply marks_add _ hm
    · unfold room; rw [hq]; omega
    exact ⟨by positivity,by rw [hq]; exact dvd_mul_left ..⟩

def stack (r d k m : ℕ) :=
  Ico (k+r+1) (k+r+1+m) ×ˢ (Ico (2^r) (2*2^r) ×ˢ stock r d k)

lemma allot (r d k m : ℕ) :
    (m*2^r)*(stock r d k).card ≤ (stock r (d+1) (k+r+1+m)).card := by
  let f (z : ℕ × ℕ × ℕ) := z.2.1*2^(z.1-r)+z.2.2
  have hh (z : ℕ × ℕ × ℕ) (hz : z ∈ stack r d k m) :
      band (f z) = z.1 ∧ f z/2^(z.1-r) = z.2.1 ∧
        f z ∈ stock r (d+1) (k+r+1+m) := by
    obtain ⟨hi,hz⟩ := mem_product.mp hz
    obtain ⟨hl,hu⟩ := mem_Ico.mp hi
    obtain ⟨hj,hv⟩ := mem_product.mp hz
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hj
    obtain ⟨hb,he,ht⟩ := digit hl h₁ h₂ hv
    refine ⟨hb,he,mem_stock.mpr ⟨?_,ht⟩⟩
    apply (band_upper _).trans_le
    exact Nat.pow_le_pow_right (by decide) (by change band (f z) = _ at hb; omega)
  have hi : Set.InjOn f ↑(stack r d k m) := by
    intro w hw z hz he
    have hw' := hh _ hw
    have hz' := hh _ hz
    have h₁ : w.1 = z.1 := hw'.1.symm.trans ((congrArg band he).trans hz'.1)
    have h₂ : w.2.1 = z.2.1 := by rw [← hw'.2.1,he,h₁,hz'.2.1]
    unfold f at he
    rw [h₁,h₂] at he
    exact Prod.ext h₁ (Prod.ext h₂ (Nat.add_left_cancel he))
  have hc := card_le_card_of_injOn f
    (show Set.MapsTo f ↑(stack r d k m) ↑(stock r (d+1) (k+r+1+m)) from
      fun _ hz => (hh _ hz).2.2) hi
  rw [stack,card_product,card_product,Nat.card_Ico,Nat.card_Ico,
    Nat.add_sub_cancel_left,show 2*2^r-2^r=2^r by omega,← mul_assoc] at hc
  exact hc

theorem digits (r d m : ℕ) : (m*2^r)^d ≤ (stock r d (d*(m+r+1))).card := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact card_pos.mpr ⟨0,mem_stock.mpr ⟨by positivity,zero_nest _⟩⟩
  | succ d ih =>
    rw [pow_succ',Nat.succ_mul,show d*(m+r+1)+(m+r+1)=d*(m+r+1)+r+1+m by omega]
    exact (Nat.mul_le_mul_left _ ih).trans (allot ..)

end Erdos749.Larch
