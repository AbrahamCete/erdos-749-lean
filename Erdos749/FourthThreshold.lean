import Erdos749.FourthDigit

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Fourth

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

open Erdos749.Trap.Flag

lemma ready (hd : 0 < d) (ht : 1024*d^2 ≤ t) :
    1 < budget d t ∧ 16 ≤ t^4 ∧ d*t ≤ t^4 ∧ 1 < d*t := by
  have hh : 1 < budget d t :=
    (Nat.le_div_iff_mul_le (by positivity : 0 < 512*d^2)).mpr (by nlinarith)
  have he : d ≤ d^2 := Nat.le_self_pow (by decide) _
  have h₁ : 16 ≤ t := by omega
  have h₂ : t^2 ≤ t^4 := Nat.pow_le_pow_right (by omega) (by decide)
  have h₃ : t ≤ t^2 := Nat.le_self_pow (by decide) _
  refine ⟨hh,by omega,?_,by have := Nat.le_mul_of_pos_left t hd; omega⟩
  exact (Nat.mul_le_mul_right t (by omega : d ≤ t)).trans (by rwa [← sq])

lemma cutoff (hd : 0 < d) (ht : 1024*d^2 ≤ t) :
    t^4 ≤ modulus d t * (t^2/(16*d)+1) ∧
    d*(256*d*t*budget d t + 2*(t^2/(16*d)+1)) < t^2 := by
  have he : d ≤ d^2 := Nat.le_self_pow (by decide) _
  have hh : t ≤ t^2 := Nat.le_self_pow (by decide) _
  have ht' : 0 < t := by omega
  constructor
  · have hq : t^2 ≤ 16*d * (t^2/(16*d)+1) :=
      (Nat.lt_mul_div_succ _ (by positivity : 0 < 16*d)).le
    rw [modulus_eq]
    calc
      _ = t^2 * t^2 := by ring
      _ ≤ t^2 * (16*d * (t^2/(16*d)+1)) := Nat.mul_le_mul_left _ hq
      _ ≤ _ := by
        rw [← mul_assoc]
        have h₁ := Nat.mul_le_mul_right (16*t^2) (show d ≤ 16*d^2 by omega)
        exact Nat.mul_le_mul_right _ (by nlinarith only [h₁])
  · have hl := Nat.div_mul_le_self t (512*d^2)
    have hq := Nat.div_mul_le_self (t^2) (16*d)
    unfold budget
    nlinarith only [Nat.mul_le_mul_right t hl,hq,show 16*d < t^2 by omega]

lemma extract (hv : Alphabet V (modulus d t) (d*t)) (hm : 0 < V.card)
    (hb : 2*modulus d t*(d*t) ≤ root (d*t) ^ alphabetExp 0 * V.card)
    (hd : 0 < d) (ht : 1024*d^2 ≤ t)
    (hf : F ⊆ range (t^4)) (hc : ∀ n, ways F F n ≤ 3) (hh : t^2 ≤ d*F.card) :
    ∃ U ∈ catalog V (modulus d t) (t^4) (budget d t), U ⊆ F := by
  obtain ⟨hs,hu⟩ := cutoff hd ht
  have ht' : 0 < t := by have := Nat.le_self_pow (by decide : 2 ≠ 0) d; omega
  have hq : 0 < modulus d t := by rw [modulus_eq]; positivity
  have ha : ¬ Flag.avoids F V (modulus d t) (budget d t) := by
    intro h
    have hc' : Cap F (0+1) := fun n => Nat.lt_succ_of_le (hc n)
    have hx := projection_split hq (hf.trans (range_mono hs)) hc'
      (b := 1) (fun _ _ hg => cap_one hg)
    rw [mul_one] at hx
    have hz := hx.trans (Nat.add_le_add_right (little hv hm hb hd ht' h) _)
    exact hu.not_ge (hh.trans (Nat.mul_le_mul_left _ hz))
  obtain ⟨U,hr,hw,he⟩ := subchoice ha
  exact ⟨U,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hr.trans hf,he⟩,hw⟩,hr⟩

end Erdos749.Trap.Fourth
