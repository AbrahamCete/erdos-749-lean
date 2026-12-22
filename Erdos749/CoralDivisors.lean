import Erdos749.CoralPlate

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

open Nat (totient)

lemma totient_mul_le (hm : 0 < m) (k : ℕ) :
    totient (m*k) ≤ totient m * k := by
  rw [Nat.totient_eq_card_coprime,Nat.totient_eq_card_coprime]
  conv_rhs => rw [← card_range k,← card_product]
  apply card_le_card_of_injOn (fun i => (i%m,i/m))
  · intro i hi
    obtain ⟨hl,hh⟩ := mem_filter.mp hi
    have hc := Nat.Coprime.of_dvd_left (dvd_mul_right m k) hh
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt i hm),?_⟩,
      mem_range.mpr (Nat.div_lt_of_lt_mul (mem_range.mp hl))⟩
    exact (show Nat.gcd m (i%m) = 1 from (Nat.gcd_comm ..).trans
      ((Nat.gcd_rec ..).symm.trans hc))
  · intro i _ j _ he
    obtain ⟨a,b⟩ := Prod.mk.inj he
    exact (Nat.mod_add_div i m).symm.trans (by rw [a,b,Nat.mod_add_div])

/-- The divisors of a factorial pay a harmonic sum. -/
lemma bands (t : ℕ) (h : ∀ i, 0 < i → i ≤ 2^t → i ∣ n) (hn : 0 < n) :
    t*totient n ≤ 2*∑ i ∈ Ico 1 (2^t), totient (n/i) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have he : 2^t ≤ (2:ℕ)^(t+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have ht := ih (fun i hi hi' => h i hi (hi'.trans he))
    have hh : totient n ≤ 2*∑ i ∈ Ico (2^t) (2^(t+1)), totient (n/i) := by
      have hs (i : ℕ) (hi : i ∈ Ico (2^t) (2^(t+1))) :
          totient n ≤ 2^(t+1)*totient (n/i) := by
        obtain ⟨a,b⟩ := mem_Ico.mp hi
        have hd := h i ((by positivity : 0 < 2^t).trans_le a) b.le
        have hu := totient_mul_le (Nat.div_pos (Nat.le_of_dvd hn hd) (by omega)) i
        rw [Nat.div_mul_cancel hd,mul_comm] at hu
        exact hu.trans (Nat.mul_le_mul_right _ b.le)
      have hh := sum_le_sum hs
      rw [sum_const,smul_eq_mul,Nat.card_Ico,← Finset.mul_sum,
        show 2^(t+1)-2^t = 2^t by rw [pow_succ];omega,pow_succ,mul_assoc] at hh
      exact Nat.le_of_mul_le_mul_left hh (by positivity)
    rw [← sum_Ico_consecutive _ (by have := (by positivity : 0 < (2:ℕ)^t);omega) he,
      Nat.succ_mul,Nat.mul_add]
    exact Nat.add_le_add ht hh

theorem many (k : ℕ) : ∃ n > 0, k * totient n < n := by
  let t := 2*k+1
  let n := (2^t).factorial
  have hn := Nat.factorial_pos (2^t)
  have he (i : ℕ) (hi : 0 < i) (h : i ≤ 2^t) : i ∣ n := Nat.dvd_factorial hi h
  have hs : ∑ i ∈ Ico 1 (2^t), totient (n/i) ≤ n := by
    let V := Ico 1 (2^t)
    have hd (i : ℕ) (hi : i ∈ V) := he i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2.le
    have hi : Set.InjOn (fun i => n/i) (↑V : Set ℕ) := by
      intro i ha j hb h
      have hf := Nat.div_mul_cancel (hd i ha)
      change n/i = n/j at h
      rw [h] at hf
      exact Nat.eq_of_mul_eq_mul_left (Nat.div_pos (Nat.le_of_dvd hn (hd j hb))
        (mem_Ico.mp hb).1) (hf.trans (Nat.div_mul_cancel (hd j hb)).symm)
    have hv : V.image (fun i => n/i) ⊆ n.divisors := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (hd i hi),hn.ne'⟩
    have H := sum_le_sum_of_subset_of_nonneg (f := totient) hv (by intros;omega)
    rw [sum_image hi,Nat.sum_totient] at H
    exact H
  have hh := (bands t he hn).trans (Nat.mul_le_mul_left 2 hs)
  have ht : 0 < totient n := Nat.totient_pos.mpr hn
  unfold t at hh
  rw [Nat.succ_mul,mul_assoc] at hh
  exact ⟨n,hn,by omega⟩

end Erdos749.Coral
