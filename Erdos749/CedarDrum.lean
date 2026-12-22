import Erdos749.CedarPair

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {a b c d e f g h i j k l m n q r s t u v w x y z R H L N M : ℕ}

/-! A discrete interpolation bound. The square substitution makes the
sample at zero a *middle* sample. No exponential conditioning cost. -/

open Polynomial

lemma drum (P : ℤ[X]) (hh : 0 < h) (hd : P.natDegree < 2*h) :
    ∃ a : ℤ, 0 < a.natAbs ∧ a.natAbs ≤ h ∧
      (P.eval 0).natAbs ≤ 2*h * (P.eval a).natAbs := by
  let S := range (2*h+1)
  let f (k : ℕ) := P.eval (-(h : ℤ) + (k : ℤ))
  let g (k : ℕ) := ((-1 : ℤ)^(2*h-k) * ((2*h).choose k : ℤ)) * f k
  have he (k : ℕ) : (g k).natAbs = (2*h).choose k * (f k).natAbs := by
    simp [g,Int.natAbs_mul,Int.natAbs_pow]
  have hs : ∑ k ∈ S, g k = 0 := by
    have hh := congrFun (fwdDiff_iter_eq_zero_of_degree_lt hd) (-(h : ℤ))
    rw [fwdDiff_iter_eq_sum_shift] at hh
    simpa [g,S,f,zsmul_eq_mul] using hh
  have hm : h ∈ S := mem_range.mpr (by omega)
  rw [← sum_erase_add _ _ hm] at hs
  have hx : (S.erase h).Nonempty :=
    ⟨0,mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image (S.erase h) (fun k => (f k).natAbs) hx
  obtain ⟨hne,hj'⟩ := mem_erase.mp hj
  have hlt : j < 2*h+1 := mem_range.mp hj'
  refine ⟨-(h : ℤ)+(j : ℤ),by omega,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos (show h ≤ 2*h by omega))
  calc
    _ = (g h).natAbs := by simp [he,f]
    _ = (∑ k ∈ S.erase h, g k).natAbs := by
      rw [eq_neg_of_add_eq_zero_right hs,Int.natAbs_neg]
    _ ≤ _ := Int.natAbs_sum_le _ _
    _ ≤ ∑ _k ∈ S.erase h, (2*h).choose h * (f j).natAbs := by
      refine sum_le_sum fun k hk => ?_
      rw [he]
      exact Nat.mul_le_mul (by simpa using Nat.choose_le_middle k (2*h)) (hmax _ hk)
    _ = _ := by
      rw [sum_const,card_erase_of_mem hm,smul_eq_mul]
      unfold S f
      rw [card_range,Nat.add_sub_cancel]
      ring

variable {A B : Finset ℕ}

def beat (r : ℕ) (A : Finset ℕ) (t x : ℕ) : ℤ[X] :=
  ∏ a ∈ A, (C ((r^10*(a-t)+x : ℕ) : ℤ) + X^2)

lemma length_beat (ha : A ⊆ range r) : (beat r A t x).natDegree ≤ 2*r := by
  have hc : A.card ≤ r := (card_le_card ha).trans_eq (card_range _)
  unfold beat
  apply (natDegree_prod_le ..).trans
  refine (sum_le_sum (g:=fun _ => 2) fun a _ => (natDegree_add_le ..).trans ?_).trans ?_
  · rw [natDegree_C,natDegree_X_pow]; decide
  rw [sum_const,smul_eq_mul]; omega

lemma sound (r : ℕ) (A : Finset ℕ) (t x : ℕ) (a : ℤ) :
    (beat r A t x).eval a = (chunk r A t (x+a.natAbs^2) : ℤ) := by
  unfold beat chunk
  rw [eval_prod,Nat.cast_prod]
  refine prod_congr rfl fun b _ => ?_
  simp [add_assoc]

def distance (u v : ℕ) := ((u:ℤ)-(v:ℤ)).natAbs

lemma sample (ha : A ⊆ range r) (hb : B ⊆ range r) (t x : ℕ) :
    ∃ j, 0 < j ∧ j ≤ r+1 ∧ distance (chunk r A t x) (chunk r B t x) ≤
      2*(r+1) * distance (chunk r A t (x+j^2)) (chunk r B t (x+j^2)) := by
  let P := beat r A t x - beat r B t x
  have hd : P.natDegree < 2*(r+1) := by
    exact (natDegree_sub_le ..).trans_lt ((max_le (length_beat ha) (length_beat hb)).trans_lt
      (by omega))
  obtain ⟨a,hj,hj',he⟩ := drum _ (by omega) hd
  refine ⟨_,hj,hj',?_⟩
  simpa [P,eval_sub,sound,distance] using he

end Erdos749.Cedar
