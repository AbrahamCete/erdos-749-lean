import Erdos749.LarchDigits

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Larch
open Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Locate a complete cluster below any prescribed cutoff. The reserved
margin pays for the smaller pitches on the other side of a dyadic boundary. -/

variable {f : ℕ → ℕ} {A : Set ℕ}

lemma previous (hf : Monotone f) (hr : 1 ≤ r) (hk : r ≤ band n)
    (ht : r ≤ f (band n - 1)) :
    ∃ a ∈ centers f, a+2^(band n-r) ≤ n ∧ n < a+2*2^(band n-r) ∧
      band n - 1 ≤ band a := by
  let k := band n
  let q := 2^(k-r)
  let a := (n/q-1)*q
  have hn : n ≠ 0 := by
    intro he
    rw [he,show band 0 = 0 by rfl] at hk; omega
  have hq : 0 < q := by unfold q; positivity
  have he : 2^r*q = 2^k := by unfold q; rw [← pow_add,Nat.add_sub_of_le hk]
  have h₁ : 2^k ≤ n := band_lower hn
  have h₂ : q ≤ 2^(k-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : 2^k = 2^(k-1)*2 := by rw [← pow_succ,Nat.sub_add_cancel (hr.trans hk)]
  have h₄ : q ≤ n := by omega
  have hd : 0 < n/q := Nat.div_pos h₄ hq
  have h₅ : a+q = n/q*q := by
    unfold a
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hd]
  have h₆ : a+q ≤ n := h₅.le.trans (Nat.div_mul_le_self ..)
  have h₇ : n < a+2*q := by
    have := Nat.lt_mul_div_succ n hq
    rw [mul_comm q,Nat.succ_mul] at this
    omega
  have h₈ : 2^k ≤ a+q := by
    rw [h₅,← he]
    exact Nat.mul_le_mul_right _ ((Nat.le_div_iff_mul_le hq).mpr (he.le.trans h₁))
  have hl : 2^(k-1) ≤ a := by omega
  have hu : k-1 ≤ band a := Nat.le_log_of_pow_le (by decide) hl
  have hf' := ht.trans (hf hu)
  have ha : band a ≤ k := band_mono (by omega)
  refine ⟨a,⟨lt_of_lt_of_le (by positivity) hl,?_⟩,h₆,h₇,hu⟩
  exact dvd_trans (Nat.pow_dvd_pow _ (show band a - f (band a) ≤ k-r by omega))
    (dvd_mul_left ..)

def complete (A : Set ℕ) (r n : ℕ) :=
  (range (n+1)).filter fun i => n*2^r ≤ i*2^r+2*n ∧ Full A i

lemma margin (hn : r ≤ band n) (hr : n < a+2*2^(band n-r)) :
    n*2^r ≤ a*2^r+2*n := by
  by_cases hx : n = 0
  · simp [hx]
  have hn' : 2^band n ≤ n := band_lower hx
  have h := Nat.mul_le_mul_right (2^r) hr.le
  rw [add_mul,mul_assoc,← pow_add,Nat.sub_add_cancel hn] at h
  omega

theorem window (hr : 1 ≤ r) (hk : d*(m+r+1)+r+2 ≤ band n)
    (h : ∀ i ∈ marks (fun _ => r) (d+1), Full A i) :
    (m*2^r)^d ≤ (complete A r n).card := by
  let k := d*(m+r+1)
  obtain ⟨a,ha,hl,hu,hb⟩ := previous (f:=fun _ => r) monotone_const hr (by omega : r ≤ band n) le_rfl
  have h₁ : 2^k*2 ≤ mesh (fun _ => r) a := by
    rw [mesh,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  have h₂ : 2^k ≤ 2^(band n-r) :=
    Nat.pow_le_pow_right (by decide) (by unfold k; omega)
  have hc : Set.MapsTo (a+·) ↑(stock r d k) ↑(complete A r n) := by
    intro i hi
    obtain ⟨hi,hm⟩ := mem_stock.mp hi
    refine mem_filter.mpr ⟨mem_range.mpr (by dsimp only; omega),?_,h _ (marks_add ha hm ?_)⟩
    · exact (margin (by omega : r ≤ band n) hu).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.le_add_right ..)) _)
    · unfold room; omega
  exact (digits r d m).trans (card_le_card_of_injOn _ hc (fun _ _ _ _ => Nat.add_left_cancel))

end Erdos749.Larch
