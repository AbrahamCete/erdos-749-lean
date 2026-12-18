import Erdos749.PartnerSelf

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Partner

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair}

def band (L : ℕ) := Finset.Ico (L^2) (4*L^2)

def costly (F : Finset ℕ) (y r L x : ℕ) :=
  100*r ≤ ∑ n ∈ band L, tax F y x n

lemma tax_sum (I T F : Finset ℕ) (y : ℕ) :
    (∑ x ∈ I, ∑ n ∈ T, tax F y x n) ≤ (F.card+1)*(∑ n ∈ T, power F y n) := by
  rw [sum_comm,Finset.mul_sum]
  refine sum_le_sum fun n _ => ?_
  unfold tax
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (touches_count I F n)

lemma costly_bound (hh : F.card ≤ 2*r) (hr : 0 < r)
    (hu : (∑ n ∈ band L, power F y n) ≤ 4*L^2) (I : Finset ℕ) :
    4*(I.filter (costly F y r L)).card ≤ L^2 := by
  let V := I.filter (costly F y r L)
  have he (x : ℕ) (hx : x ∈ V) : 100*r ≤ ∑ n ∈ band L, tax F y x n :=
    (mem_filter.mp hx).2
  have hb := sum_le_sum (s := V) he
  rw [sum_const,smul_eq_mul] at hb
  have hh' : F.card+1 ≤ 3*r := by omega
  have hw := hb.trans ((tax_sum V (band L) F y).trans (Nat.mul_le_mul hh' hu))
  apply Nat.le_of_mul_le_mul_right _ hr
  change 4*V.card*r ≤ _
  nlinarith only [hw,Nat.zero_le (r*L^2)]

lemma count_cap (hl : L^2 ≤ x) (hh : x < 2*L^2) (hf : F ⊆ range (2*L^2))
    (hc : ∀ n, count F n ≤ g) (ht : 100*r ≤ (1+y)^g) (hb : ¬costly F y r L x) (n : ℕ) :
    count (insert x F) n ≤ g := by
  by_cases ha : touches F x n
  · have hn : n ∈ band L := by
      rw [band,mem_Ico]
      rcases ha with h|⟨a,ht,h⟩
      · omega
      · have := mem_range.mp (hf ht)
        omega
    by_contra! h
    have := hc n
    have := one_more F x n
    have he : count F n = g := by omega
    apply hb
    refine le_trans ?_ (single_le_sum (f := tax F y x) (fun _ _ => Nat.zero_le _) hn)
    rwa [tax,ite_eq_left ha,power,he]
  · exact (no_more ha).trans (hc n)

lemma power_sum (hb : ¬costly F y r L x) :
    (∑ n ∈ band L, power (insert x F) y n) ≤
      (∑ n ∈ band L, power F y n) + 100*y*r := by
  refine (sum_le_sum (s := band L) (fun n _ => power_step F x y n)).trans ?_
  rw [sum_add_distrib,← Finset.mul_sum]
  unfold costly at hb
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left y (le_of_not_ge hb)).trans_eq (by ring)) _

end Erdos749.Trap.Partner
