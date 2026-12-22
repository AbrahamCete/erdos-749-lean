import Erdos749.BasaltDescent

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Basalt
open Packets Fault

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}

variable (W : Survey F w)

def reading (i x : ℕ) := log (row F (W.read i) x).card/log 2
def expense (m x : ℕ) := ∑ i ∈ range m, reading W i x/2^i

lemma geometric (m : ℕ) : ∑ i ∈ range m, (1:ℝ)/2^i ≤ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ']
    calc
      _ = (∑ i ∈ range m, (1:ℝ)/2^i)/2 + 1 := by
        rw [sum_div]
        simp only [pow_succ,pow_zero,div_one,div_mul_eq_div_div]
      _ ≤ _ := by linarith

lemma reading_le (i : ℕ) (hx : x ∈ F) :
    reading W i x ≤ score F (W.read i) x + 1 := by
  let M := (row F (W.read i) x).card
  have hn : 0 < M := card_pos.mpr ⟨x,row_self hx⟩
  have hl := Nat.lt_pow_succ_log_self (by decide : 1 < 2) M
  have hh := log_le_log (show (0:ℝ) < M by exact_mod_cast hn)
    (show (M:ℝ) ≤ 2^(Nat.log 2 M+1) by exact_mod_cast hl.le)
  rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hh
  exact (div_le_iff₀ (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr hh

lemma expense_le (m : ℕ) (hx : x ∈ F) : expense W m x ≤ mass W 0 m x + 2 := by
  unfold expense mass
  simp only [Nat.zero_add]
  refine le_trans ?_ (add_le_add (le_refl _) (geometric m))
  rw [← sum_add_distrib]
  exact sum_le_sum (fun i _ => by
    rw [← add_div]; exact div_le_div_of_nonneg_right (reading_le W i hx) (by positivity))

def limit (w C : ℕ) : ℝ := (w:ℝ)*Nat.log 2 C+24

def costly (m C t : ℕ) := F.filter fun x => limit w C + 2*t < expense W m x

theorem outlier (hc : height F ≤ C) (m t : ℕ) :
    2^t * (costly W m C t).card ≤ F.card := by
  by_contra! h
  let X := costly W m C t
  have hp : X.Nonempty := card_pos.mp
    (Nat.pos_of_dvd_of_pos (dvd_mul_left ..) ((Nat.zero_le _).trans_lt h))
  have hs : X ⊆ F := filter_subset ..
  obtain ⟨x,hx,he⟩ := descent W hs hp h.le 0 m
  have hh := (mem_filter.mp hx).2
  have hr : (w:ℝ)*rank X ≤ (w:ℝ)*Nat.log 2 C :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (Nat.log_mono_right ((height_mono hs).trans hc))) (by positivity)
  have := expense_le W m (hs hx)
  simp only [charge,pow_zero,Nat.cast_zero,mul_zero,add_zero,div_one] at he
  unfold limit at hh
  linarith

end Erdos749.Basalt
