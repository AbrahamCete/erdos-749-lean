import Erdos749.FiniteLower

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Angular

/-!
A uniform bound on reward minus the cost of the large values of r.
Whenever this expression is positive the second moment is O(log N);
the other case is immediate. No assumption on r is used.
-/

def pressure (g M : ℕ) (A : Set ℕ) (N : ℕ) :=
  logPayment A g N - (1 + 1/(M:ℝ)) * logPenalty A g N

variable {d : Data} {g M : ℕ}

lemma fees_bound (A : Set ℕ) (g N : ℕ) :
    fees A g N ≤ logPenalty A g N + 2*(g:ℝ) * E A N := by
  rw [fees,logPenalty,E,Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun s _ => ?_
  rw [← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ (den_pos _).le
  by_cases hk : sumRep A s = 2*g+1
  · have hh : ∃ a ∈ A, a+a=s := by
      by_contra! h
      obtain ⟨k,hk⟩ := even_away h
      omega
    rw [exceptional,ite_eq_left hh,excess,ite_eq_left (by omega)]
    have he : (sumRep A s:ℝ) = 2*g+1 := by exact_mod_cast hk
    rw [he]
    linarith only [penalty_ge g (sumRep A s)]
  · have he : excess g (sumRep A s) = penalty g (sumRep A s) := by
      unfold excess penalty
      split_ifs <;> first | rfl | omega
    rw [he]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) (exceptional_nn A s))

lemma reward_cap (g M : ℕ) (A : Set ℕ) (N : ℕ) : pressure g M A N ≤ balance A (beta g) (4*g) N := by
  have hh : 0 ≤ logPenalty A g N :=
    sum_nonneg fun s _ => div_nonneg (penalty_ge g _) (den_pos _).le
  exact le_trans (sub_le_sub_left (le_mul_of_one_le_left hh (by
    exact le_add_of_nonneg_right (by positivity))) _) (reward_balance A g N)

def fixedCharge (d : Data) (g : ℕ) : ℝ := d.scale * (6*g:ℝ) + central d g

lemma full_bridge (h : d.Limited g M) (A : Set ℕ) (N : ℕ) {η : ℝ} (he : 0 < η) :
    (d.scale:ℝ) * pressure g M A N ≤
      line (box A (N/2)) d.credit - full d (box A (N/2)) +
      (d.scale:ℝ) * beta g * (η * Q A N + 2/η) + fixedCharge d g * E A N := by
  have hs : 0 < (d.scale:ℝ) := by exact_mod_cast h.valid.sp
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast h.pos
  have hn : 0 ≤ (2*g:ℝ) * E A N := mul_nonneg (by positivity)
    (sum_nonneg fun _ _ => div_nonneg (exceptional_nn A _) (den_pos _).le)
  have hc : fees A g N / M ≤ logPenalty A g N / M + 2*(g:ℝ) * E A N := by
    refine le_trans (div_le_div_of_nonneg_right (fees_bound A g N) (by linarith : 0 ≤ (M:ℝ))) ?_
    rw [add_div]
    exact add_le_add_right (div_le_self hn hm) _
  have hx := finite_lower h A N
  rw [mul_div_assoc] at hx
  have ht := reward_balance A g N
  unfold balance at ht
  have hb : 0 ≤ beta g := by unfold beta; positivity
  unfold fixedCharge pressure
  simp only [div_eq_mul_inv] at hc hx ⊢
  have hf := full_charge A N he
  rw [div_eq_mul_inv] at hf
  linarith only [hx,mul_le_mul_of_nonneg_left hc hs.le,mul_le_mul_of_nonneg_left ht hs.le,
    mul_le_mul_of_nonneg_left hf (mul_nonneg hs.le hb),mul_le_mul_of_nonneg_left (energy_le_Q A N) hs.le]

lemma log_short (N H : ℕ) : log (pt (2*(N/2)+H)) ≤ log (pt N) + log (pt H) := by
  rw [← log_mul (pt_pos _).ne' (pt_pos _).ne']
  apply log_le_log (pt_pos _)
  have hh : 2*((N/2:ℕ):ℝ) ≤ N := by exact_mod_cast (show 2*(N/2) ≤ N by omega)
  unfold pt
  push_cast
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) N) (Nat.cast_nonneg (α := ℝ) H)]

lemma cost_nn (d : Data) : 0 ≤ (d.cost:ℝ) := by
  rw [cost_eq]
  exact add_nonneg (sq_nonneg _) (agg_nonneg _ _ fun _ => sq_nonneg _)

lemma width_short {N K : ℕ} (h : K ≤ N) (H : ℕ) :
    width (min K (N/2)) (2*(N/2)+H) ≤ width K N + log (pt H) + log 2 := by
  have hh : pt K ≤ 2 * pt (min K (N/2)) := by
    have hc : (K:ℝ) ≤ 2 * ((min K (N/2):ℕ):ℝ) + 1 := by
      exact_mod_cast (show K ≤ 2 * min K (N/2) + 1 by omega)
    unfold pt
    linarith
  have hl := log_le_log (pt_pos K) hh
  rw [log_mul (by norm_num) (pt_pos _).ne'] at hl
  unfold width
  linarith only [hl,log_short N H]

theorem pressure_estimate (h : d.Limited g M) :
    ∃ B ≥ (0:ℝ), ∀ L : ℕ, 4 ≤ L → ∃ C : ℝ, ∀ {A : Set ℕ} {K N : ℕ},
      (∀ a ∈ A, K ≤ a) → K ≤ N →
      (d.scale:ℝ) * pressure g M A N ≤ (d.cost:ℝ) * width K N + B*u L*Q A N + C := by
  obtain ⟨B,hB,hb⟩ := finite_upper_on h.valid
  have hs : 0 < (d.scale:ℝ) := by exact_mod_cast h.valid.sp
  have ht : 0 ≤ fixedCharge d g := add_nonneg (by positivity) (central_nn h.valid)
  have hp : 0 ≤ beta g := by unfold beta; positivity
  refine ⟨B + d.scale*beta g + fixedCharge d g,by positivity,?_⟩
  intro L hL
  obtain ⟨C,hC⟩ := hb L hL
  refine ⟨C + d.cost * (log (pt (L^2)) + log 2) + d.scale * beta g * (2/u L) +
    fixedCharge d g * (1/u L + 1),?_⟩
  intro A K N ha hk
  have hf : Above (box A (N/2)) (min K (N/2)) :=
    fun a hh => le_trans (min_le_left _ _) (ha a (mem_box.mp hh).2)
  have hu := u_pos (show 0 < L by omega)
  linarith only [full_bridge h A N hu,hC (box_range A (N/2)) hf (min_le_right _ _),
    mul_le_mul_of_nonneg_left (diagonal_charge A N hu) ht,
    mul_le_mul_of_nonneg_left (energy_le_Q A N) (mul_nonneg hB hu.le),
    mul_le_mul_of_nonneg_left (width_short hk (L^2)) (cost_nn d)]

lemma low_empty {A : Set ℕ} {K n : ℕ} (h : ∀ a ∈ A, K ≤ a) (hn : n < K) :
    sumRep A n = 0 ∧ exceptional A n = 0 := by
  constructor
  · by_contra! hh
    obtain ⟨a,ha,b,_,he⟩ := Set.mem_add.mp (sumRep_pos.mp (Nat.pos_of_ne_zero hh))
    have := h a ha
    omega
  · rw [exceptional,ite_eq_right]
    rintro ⟨a,ha,he⟩
    have := h a ha
    omega

lemma scale_budget {A : Set ℕ} {K N : ℕ} (ha : ∀ a ∈ A, K ≤ a) (hk : K ≤ N) (g M : ℕ) :
    2 * pressure g M A N + Q A N ≤ (beta g ^ 2 + 8*(g:ℝ)) * width K N := by
  have hh : 2*beta g * R A N + 8*(g:ℝ) * E A N ≤
      Q A N + (beta g ^ 2 + 8*(g:ℝ)) * width K N := by
    refine le_trans ?_ (add_le_add_right
      (mul_le_mul_of_nonneg_left (invAt_le hk) (by positivity : 0 ≤ beta g ^ 2 + 8*(g:ℝ))) _)
    rw [R,E,Q,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun s _ => ?_
    by_cases hs : K ≤ s
    · have h : exceptional A s ≤ 1 := by unfold exceptional; split <;> norm_num
      rw [invAt,ite_eq_left hs]
      have := den_pos s
      field_simp
      linarith only [sq_nonneg ((sumRep A s:ℝ) - beta g),
        mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) g)]
    · obtain ⟨h₁,h₂⟩ := low_empty ha (not_le.mp hs)
      rw [h₁,h₂]
      simp [invAt,hs]
  have hr := reward_cap g M A N
  unfold balance at hr
  linarith only [hh,hr]

/-- Retain a small positive coefficient on the second moment. It will
pay for all representations involving an element below the window. -/
theorem restricted_pressure (h : d.Limited g M) {p : ℝ} (hp : (d.cost:ℝ) < p * d.scale) :
    ∃ δ > (0:ℝ), ∃ C : ℝ, ∀ {A : Set ℕ} {K N : ℕ}, (∀ a ∈ A, K ≤ a) → K ≤ N →
      pressure g M A N + δ * Q A N ≤ p * width K N + C := by
  obtain ⟨B,hB,hb⟩ := pressure_estimate h
  have hs : 0 < (d.scale:ℝ) := by exact_mod_cast h.valid.sp
  have hp' : 0 < p := pos_of_mul_pos_left ((cost_nn d).trans_lt hp) hs.le
  let k := beta g ^ 2 + 8*(g:ℝ)
  let x := (p*d.scale - d.cost)/(k+1)
  have hk : 0 ≤ k := by unfold k; positivity
  have hx : 0 < x := div_pos (sub_pos.mpr hp) (by positivity)
  have hx' : (d.cost:ℝ) + x*k ≤ p*d.scale := by
    have hh : x*(k+1) = p*d.scale - d.cost := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨L,hl⟩ := exists_nat_gt (max 4 (2*B/x))
  have hL : 4 ≤ L := by exact_mod_cast ((le_max_left _ _).trans hl.le : (4:ℝ) ≤ L)
  have hu : B * u L ≤ x/2 := by
    have ha := (div_lt_iff₀ hx).mp ((le_max_right _ _).trans_lt hl)
    rw [u, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : 0 < (L:ℝ))]
    linarith only [ha]
  obtain ⟨C,hC⟩ := hb L hL
  let y := (d.scale:ℝ) + 2*x
  have hy : 0 < y := by unfold y; positivity
  refine ⟨(x/2)/y,by positivity,C/y,?_⟩
  intro A K N ha ht
  have hw : (d.cost:ℝ) + x*k ≤ y*p := by
    unfold y
    linarith only [hx',mul_pos hx hp']
  have hb' : 2 * pressure g M A N + Q A N ≤ k * width K N := scale_budget ha ht g M
  apply le_of_mul_le_mul_left _ hy
  rw [mul_add,mul_add,← mul_assoc,mul_div_cancel₀ _ hy.ne',mul_div_cancel₀ _ hy.ne']
  have hh := mul_le_mul_of_nonneg_left hb' hx.le
  have hy' := mul_le_mul_of_nonneg_right hw (width_nn ht)
  unfold y at *
  linarith only [hh,hy',hC ha ht,mul_le_mul_of_nonneg_right hu (Q_nn A N)]

theorem pressure_uniform (h : d.Limited g M) {p : ℝ} (hp : (d.cost:ℝ) < p * d.scale) :
    ∀ᶠ N in atTop, ∀ A : Set ℕ, pressure g M A N ≤ p * log (pt N) := by
  have hs : 0 < (d.scale:ℝ) := by exact_mod_cast h.valid.sp
  obtain ⟨b,hb,hb'⟩ := exists_between ((div_lt_iff₀ hs).mpr hp)
  obtain ⟨δ,hδ,C,hC⟩ := restricted_pressure h ((div_lt_iff₀ hs).mp hb)
  filter_upwards [log_tendsto.eventually_gt_atTop (C/(p-b))] with N hn A
  have hx := hC (A := A) (fun _ _ => Nat.zero_le _) (Nat.zero_le N)
  rw [width_zero] at hx
  linarith only [hx,mul_nonneg hδ.le (Q_nn A N),(div_lt_iff₀ (sub_pos.mpr hb')).mp hn]

end Erdos749.Angular
