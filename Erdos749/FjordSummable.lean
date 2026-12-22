import Erdos749.FjordLog

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-! Missing sums have finite logarithmic-logarithmic weight, even
after multiplication by every fixed polynomial in log log. -/

variable {A : Set ℕ} {S : Finset ℕ}
open scoped Pointwise

lemma shell_partial (h : ∀ t ∈ S, t ∈ shell i) : ∑ t ∈ S, (t:ℝ)⁻¹ ≤ 4 :=
  (sum_le_sum_of_subset_of_nonneg (fun _ ht => h _ ht) (fun _ _ _ => by positivity)).trans
    (shell_mass i)

lemma shell_partial_many (h : ∀ t ∈ S, t ≠ 0 ∧ t < 4^n ∧ t ∉ A+A) :
    (∑ t ∈ S, (t:ℝ)⁻¹) ≤ 4 * (gaps A n).card := by
  have he (t : ℕ) (ht : t ∈ S) : Nat.log 4 t ∈ gaps A n := by
    obtain ⟨hp,hu,hc⟩ := h t ht
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.log_lt_of_lt_pow hp hu),t,log_shell hp,hc⟩
  rw [← sum_fiberwise_of_maps_to he]
  calc
    _ ≤ ∑ _ ∈ gaps A n, (4:ℝ) := by
      apply sum_le_sum
      intro i _
      apply shell_partial (i:=i)
      intro t ht
      obtain ⟨hh,rfl⟩ := mem_filter.mp ht
      exact log_shell (h _ hh).1
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

def layer (t : ℕ) := band (Nat.log 4 t)

lemma layer_limits (ht : 4 ≤ t) (hm : layer t = m) :
    (2:ℝ)^m ≤ log t ∧ log t ≤ 2^(m+1)*2 ∧ t < 4^(2^(m+1)) := by
  subst m
  have h₁ : 1 ≤ Nat.log 4 t := Nat.le_log_of_pow_le (by decide) ht
  have h₂ : t < 4^(2^(layer t+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 4) t).trans_le
      (Nat.pow_le_pow_right (by decide) (band_upper _))
  refine ⟨le_trans ?_ (log4_low (by omega)),?_,h₂⟩
  · exact_mod_cast band_lower (show Nat.log 4 t ≠ 0 by omega)
  have he := log_le_log (by exact_mod_cast (show 0 < t by omega) : (0:ℝ)<t)
    (Nat.cast_le.mpr h₂.le)
  push_cast at he
  rw [log_pow] at he
  have hl : log 4 ≤ 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    push_cast; linarith [log_two_lt_d9]
  push_cast at he
  exact he.trans (mul_le_mul_of_nonneg_left hl (by positivity))

def term (d t : ℕ) := (log (log t))^d / ((t:ℝ)*log t)

lemma term_limits (ht : 4 ≤ t) (hm : layer t = m) (d : ℕ) :
    0 ≤ term d t ∧ term d t ≤ ((↑m+2:ℝ)^d/2^m) * (t:ℝ)⁻¹ := by
  obtain ⟨hl,hu,_⟩ := layer_limits ht hm
  have h₁ : 1 ≤ log t := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hl
  have hp : 0 < log t := by linarith
  have hh : log (log t) ≤ (m:ℝ)+2 := by
    have := log_le_log hp hu
    rw [log_mul (by positivity) (by positivity),log_pow,Nat.cast_add,Nat.cast_one] at this
    nlinarith [log_two_lt_d9,Nat.cast_nonneg (α:=ℝ) m]
  unfold term
  rw [mul_comm (t:ℝ),← div_div,← div_eq_mul_inv]
  refine ⟨div_nonneg (div_nonneg (pow_nonneg (log_nonneg h₁) _) hp.le) (by positivity),?_⟩
  exact div_le_div_of_nonneg_right
    (div_le_div₀ (by positivity) (pow_le_pow_left₀ (log_nonneg h₁) hh d) (by positivity) hl)
    (by positivity)

def layerBill (d m : ℕ) := (40:ℝ)*(m+2)^d / 2^height (m+1)

lemma Sparse.partial (h : Sparse A) (d : ℕ)
    (hs : ∀ t ∈ S, 4 ≤ t ∧ t ∉ A+A ∧ layer t = m) :
    (∑ t ∈ S, term d t) ≤ layerBill d m := by
  have hc : ((gaps A (2^(m+1))).card:ℝ)*2^height (m+1) ≤ 5*2^(m+1) := by
    exact_mod_cast h (m+1)
  have hm : (∑ t ∈ S, (t:ℝ)⁻¹) ≤ 4 * (gaps A (2^(m+1))).card :=
    shell_partial_many (fun t ht => by
      obtain ⟨hl,hu,he⟩ := hs t ht
      exact ⟨by omega,(layer_limits hl he).2.2,hu⟩)
  calc
    _ ≤ ∑ t ∈ S, (((m:ℝ)+2)^d/2^m) * (t:ℝ)⁻¹ := sum_le_sum (fun t ht =>
      (term_limits (hs t ht).1 (hs t ht).2.2 d).2)
    _ ≤ (((m:ℝ)+2)^d/2^m) * (4 * (gaps A (2^(m+1))).card) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hm (by positivity)
    _ ≤ _ := by
      unfold layerBill
      rw [pow_succ (2:ℝ) m] at hc
      field_simp
      linarith only [hc]

lemma bill_group (d n : ℕ) (hs : ∀ m ∈ S, height (m+1) = n) :
    ∑ m ∈ S, layerBill d m ≤ 40 * ((n:ℝ)^(2*(d+1)) * (1/2:ℝ)^n) := by
  have hx (m : ℕ) (hm : m ∈ S) : m+2 ≤ n*n := by
    rw [← hs m hm]
    exact height_square _
  have hc : S.card ≤ n*n := (card_le_card (t:=range (n*n)) (fun m hm =>
    mem_range.mpr (by have := hx m hm; omega))).trans_eq (card_range _)
  calc
    _ ≤ ∑ _ ∈ S, (40:ℝ)*((n:ℝ)*n)^d/2^n := by
      apply sum_le_sum
      intro m hm
      rw [layerBill,hs _ hm]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hx m hm) _) (by norm_num))
          (by positivity)
    _ ≤ ((n:ℝ)*n)*(40*((n:ℝ)*n)^d/2^n) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
    _ = _ := by rw [pow_mul,pow_succ (_^2),one_div,inv_pow]; ring

lemma summable_layers (d : ℕ) : Summable (layerBill d) := by
  let f (n : ℕ) := 40 * ((n:ℝ)^(2*(d+1)) * (1/2:ℝ)^n)
  have hf : Summable f :=
    (summable_pow_mul_geometric_of_norm_lt_one (2*(d+1))
      (show ‖(1/2:ℝ)‖ < 1 by norm_num)).mul_left 40
  apply summable_of_sum_le (c:=∑' i, f i) (fun n => show 0 ≤ layerBill d n by
    unfold layerBill; positivity)
  intro U
  let g (m : ℕ) := height (m+1)
  have h (m : ℕ) (hm : m ∈ U) : g m ∈ U.image g := mem_image_of_mem g hm
  rw [← sum_fiberwise_of_maps_to h]
  refine le_trans (sum_le_sum ?_) (hf.sum_le_tsum (U.image g) (fun _ _ => by unfold f; positivity))
  exact fun n _ => bill_group d n (fun _ hm => (mem_filter.mp hm).2)

/-- The exceptional set is small even for the divergent weights
`(log log t)^d / (t log t)`, for every fixed natural d. -/
theorem Sparse.summable (h : Sparse A) (d : ℕ) :
    Summable fun t : ℕ => if 4 ≤ t ∧ t ∉ A+A then term d t else 0 := by
  have hn : ∀ t : ℕ, 0 ≤ (if 4 ≤ t ∧ t ∉ A+A then term d t else 0) := by
    intro t
    split
    · next ht => exact (term_limits ht.1 rfl d).1
    exact le_rfl
  apply summable_of_sum_le (c:=∑' m, layerBill d m) hn
  intro U
  rw [← sum_filter]
  let V := U.filter (fun t => 4 ≤ t ∧ t ∉ A+A)
  have hx (t : ℕ) (ht : t ∈ V) : layer t ∈ V.image layer := mem_image_of_mem layer ht
  rw [← sum_fiberwise_of_maps_to hx]
  refine le_trans (sum_le_sum ?_) ((summable_layers d).sum_le_tsum _ (fun _ _ =>
    by unfold layerBill; positivity))
  intro m _
  apply h.partial
  intro t ht
  obtain ⟨ht',he⟩ := mem_filter.mp ht
  obtain ⟨_,hl,hu⟩ := mem_filter.mp ht'
  exact ⟨hl,hu,he⟩

/-- All conclusions refer to the same set. -/
theorem exceptional :
    ∃ (A : Set ℕ) (K : ℕ), LogFull (A+A) ∧ Sparse A ∧ Capped A K ∧
      (∀ d : ℕ, ∀ᶠ N : ℕ in atTop, ∀ t ≤ N, (sumRep A t : ℝ)^d ≤ log N) ∧
      (∀ d : ℕ, ∀ᶠ N : ℕ in atTop, N^d ≤ (box A N).card^(2*d+1)) ∧
      ∀ d : ℕ, Summable fun t : ℕ => if 4 ≤ t ∧ t ∉ A+A then
        (log (log t))^d / ((t:ℝ)*log t) else 0 := by
  obtain ⟨A,K,hc,hs⟩ := pruned
  exact ⟨A,K,Sparse.log_full hs,hs,hc,Capped.subpower hc,Sparse.growth hs,Sparse.summable hs⟩

end Erdos749.Fjord
