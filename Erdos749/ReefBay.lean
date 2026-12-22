import Erdos749.ReefIsles

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

open Polynomial

def period (m t : ℕ) := 3^(m*(2*t))-1

variable {e : Register t n} {ht : 0 < t}

lemma island_poly (ht : 0 < t) (e : Register t n) (hj : 0 < j) (hd : j ∣ t) :
    (∏ i ∈ island e j, (wheel ht e).part i) = X^(2*j)-1 := by
  trans ∏ i ∈ j.divisors, panel i
  · refine prod_bij (fun i _ => (e i).val) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi; exact Nat.mem_divisors.mpr ⟨(includes ..).mp hi,hj.ne'⟩
    · intro i _ l _ he;exact e.injective (Subtype.ext he)
    · intro l hl
      obtain ⟨i,he⟩ := e.surjective ⟨l,Nat.divisors_subset_of_dvd ht.ne' hd hl⟩
      have ha : (e i).val=l := by rw [he]
      exact ⟨i,(includes ..).mpr (by rw [ha];exact (Nat.mem_divisors.mp hl).1),ha⟩
  unfold panel
  rw [← Polynomial.prod_comp,prod_cyclotomic_eq_X_pow_sub_one hj,sub_comp,pow_comp,
    X_comp,one_comp,← pow_mul]

theorem island_span (hg : Fine (wheel ht e) k) (hm : 0 < m)
    (hj : 0 < j) (hd : j ∣ t) :
    circumference ((wheel ht e).radix m) (island e j) = period m j := by
  apply (Nat.cast_injective (R := ℤ))
  rw [period,circumference,Nat.cast_prod,
    Nat.cast_sub (one_le_pow₀ (by decide : 1 ≤ (3:ℕ))),
    Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat,pow_mul]
  simp_rw [(wheel ht e).radix_cast hg hm]
  rw [← eval_prod,island_poly ht e hj hd,eval_sub,eval_pow,eval_X,eval_one]

lemma ordinary_period (hm : 0 < m) (hj : 0 < j) (hd : j ∣ t) :
    Ordinary (m*(2*t)) (period m j) :=
  ⟨_,Nat.mul_pos hm (Nat.mul_pos (by decide : 0 < 2) hj),
    Nat.mul_dvd_mul_left _ (Nat.mul_dvd_mul_left _ hd),rfl,four rfl⟩

lemma period_gt (hm : 0 < m) (hj : 0 < j) : 1 < period m j := by
  have hh : 3 ≤ 3^(m*(2*j)) := Nat.le_self_pow (by
    exact (Nat.mul_pos hm (Nat.mul_pos (by decide : 0 < 2) hj)).ne') _
  unfold period;omega

lemma period_lt (hk : 0 < k) (h : k*j ≤ t) :
    (period m j)^k ≤ period m t := by
  have hl : period m j < 3^(m*(2*j)) := Nat.sub_lt (by positivity) (by decide)
  have he : m*(2*j)*k ≤ m*(2*t) := by
    rw [mul_assoc,mul_assoc,mul_comm j k]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
  have hh : (period m j)^k < 3^(m*(2*t)) := (Nat.pow_lt_pow_left hl hk.ne').trans_le
    (by rw [← pow_mul];exact Nat.pow_le_pow_right (by decide : 0 < 3) he)
  unfold period at *;omega

end Erdos749.Reef
