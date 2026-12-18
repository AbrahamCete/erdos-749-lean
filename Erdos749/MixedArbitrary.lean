import Erdos749.MixedThreshold

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
A size-only old history is enough for the obstruction. For a fixed
multiple of the reference span, the response may have as few as P/C
elements and a self cap growing as P^(1/32). This matches the logarithmic
order in arbitrary-history formulations without imposing any accuracy
parameter on the old set.
-/

open Filter

variable {P k C : ℕ}

def critical (P : ℕ) := log (P:ℝ) / log (log (P:ℝ))

lemma calibrated.comparable (h : calibrated P C k) (hc : C ≤ k) :
    4*k ≤ critical P ∧ critical P ≤ 128*k := by
  have hk := h.hk
  have hk' : (256:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ : (0:ℝ) < k := by linarith
  have hk₁ : (0:ℝ) < log k := log_pos (by linarith)
  have hlo : 4*k^(20*k) ≤ P := (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ h.hu) _)).trans h.lo
  have h₁ := log_large hk hlo
  have h₂ := log_le_log hk₀ h₁
  have h₃ : 20*k*log k ≤ log P := by
    have hu : (k:ℝ)^(20*k) ≤ P := by exact_mod_cast (by omega : k^(20*k) ≤ P)
    have ht := log_le_log (by positivity) hu
    rw [log_pow] at ht
    push_cast at ht
    exact ht
  have h₄ : log P ≤ 128*k*log k := by
    have hu : (P:ℝ) ≤ (k:ℝ)^(128*k) := by
      have hh := h.hi.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hc) _)
      rw [← sq,← pow_mul,show 2*(64*k) = 128*k by ring] at hh
      exact_mod_cast hh
    have ht := log_le_log (hk₀.trans_le (Nat.cast_le.mpr h.big)) hu
    rw [log_pow] at ht
    push_cast at ht
    exact ht
  have h₅ : log P ≤ (k:ℝ)^3 := by
    calc
      _ ≤ _ := h₄
      _ ≤ (k:ℝ)*k*k := by
        gcongr
        · linarith
        · exact log_le_self hk₀.le
      _ = _ := by ring
  have h₆ := log_le_log (hk₀.trans_le h₁) h₅
  rw [log_pow] at h₆
  norm_num at h₆
  unfold critical
  rw [le_div_iff₀ (hk₁.trans_le h₂),div_le_iff₀ (hk₁.trans_le h₂)]
  constructor <;> nlinarith

theorem arbitrary_old (hc : 0 < C) :
    ∀ᶠ P : ℕ in atTop, ∃ D ⊆ range (P^2),
      D.card ≤ P ∧ (D.card:ℝ)*(critical P)^2 ≤ 65536*P ∧
      (∀ n, (ways D D n:ℝ) ≤ 36*critical P) ∧
      ∀ F ⊆ range (C*P^2), P ≤ C*F.card → (∀ n, (ways F F n)^32 ≤ P) →
        ∃ n, critical P ≤ 128*ways D F n := by
  apply eventually_atTop.mpr
  refine ⟨4*((256+C)*C)^(20*(256+C)),?_⟩
  intro P hp
  obtain ⟨k,hk,h⟩ := calibrate (by omega : 256 ≤ 256+C) hc hp
  have hk₀ : 0 < k := by omega
  have hC : C ≤ k := by omega
  obtain ⟨D,hd,hs,hr,ht⟩ := lower h
  have he := h.comparable hC
  have hm : D.card*k^2 ≤ 4*P := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hc)).trans hs
  refine ⟨D,hd,?_,?_,?_,?_⟩
  · have := (Nat.mul_le_mul_left D.card (by nlinarith : 4 ≤ k^2)).trans hm
    omega
  · have h₁ : (D.card:ℝ)*k^2 ≤ 4*P := by exact_mod_cast hm
    have h₂ := he.1
    have h₃ := he.2
    have ht₀ : 0 ≤ critical P := le_trans (by positivity) h₂
    calc
      _ ≤ (D.card:ℝ)*(128*k:ℝ)^2 := by gcongr
      _ ≤ _ := by linarith only [h₁]
  · intro n
    have hh : (ways D D n:ℝ) ≤ 144*k := by exact_mod_cast hr n
    linarith only [he.1,hh]
  · intro F hf hl hF
    have hu : (C*P)/k^10 ≤ F.card := by
      apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < k^10)
      have hb : C^2 ≤ k^10 :=
        (Nat.pow_le_pow_left hC _).trans (Nat.pow_le_pow_right hk₀ (by decide))
      calc
        _ ≤ C*P := by rw [mul_comm]; exact Nat.mul_div_le _ _
        _ ≤ C*(C*F.card) := Nat.mul_le_mul_left C hl
        _ = F.card * C^2 := by ring
        _ ≤ F.card * k^10 := Nat.mul_le_mul_left F.card hb
    have hs' : ∀ n, ways F F n ≤ (k*C)^(2*k) := by
      intro n
      apply le_of_pow_le_pow_left₀ (by decide : 32 ≠ 0) (by positivity)
      rw [← pow_mul,show 2*k*32 = 64*k by ring]
      exact (hF n).trans h.hi
    have hv : C ≤ 4*C^2 := by nlinarith
    have hw : C*P^2 ≤ (C*P)^2 := by
      rw [mul_pow]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    obtain ⟨n,hn⟩ := ht C hc hv F (hf.trans (range_mono hw)) hu hs'
    exact ⟨n,he.2.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn) (by norm_num))⟩

/-- No interval-packet theorem against arbitrary old sets of
square-root size can improve the mixed order to little-o, even with
only P² distinct sums required of the response. -/
theorem arbitrary_interval (hc : 0 < C) (H : ℕ) :
    ∀ᶠ P : ℕ in atTop, ∃ D ⊆ range (P^2), D.card ≤ P ∧
      (∀ n, (ways D D n:ℝ) ≤ 36*critical P) ∧
      ∀ F ⊆ range (C*P^2), P^2 ≤ (support F).card → (∀ n, ways F F n ≤ H) →
        ∃ n, critical P ≤ 128*ways D F n := by
  filter_upwards [arbitrary_old hc, eventually_ge_atTop (H^32)] with P h hp
  obtain ⟨D,hd,hs,_,hr,ht⟩ := h
  refine ⟨D,hd,hs,hr,?_⟩
  intro F hf hl hF
  have hh : P^2 ≤ F.card^2 := by
    refine hl.trans (card_image_le.trans ?_)
    rw [pairs,card_product,sq]
  have h₁ : P ≤ F.card := le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hh
  exact ht F hf (h₁.trans (Nat.le_mul_of_pos_left _ hc)) (fun n =>
    (Nat.pow_le_pow_left (hF n) _).trans hp)

end Erdos749.Mixed
