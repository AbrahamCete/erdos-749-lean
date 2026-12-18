import Erdos749.Payment

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Pointwise Classical
noncomputable section
namespace Erdos749

/-! Abel transfer, with the strict liminf margin kept explicit. -/

def hit (S : Set ℕ) (s : ℕ) : ℝ := if s ∈ S then 1 else 0
def harmonic (S : Set ℕ) (N : ℕ) := ∑ s ∈ range N, hit S s / den s
def upperLogDensity (S : Set ℕ) :=
  atTop.limsup (fun N => harmonic S N / log (pt N))

lemma hit_nn (S : Set ℕ) (s : ℕ) : 0 ≤ hit S s := by unfold hit; split <;> norm_num

lemma sum_hit (S : Set ℕ) (N : ℕ) : ∑ s ∈ range N, hit S s = preCount S N := by
  simp [hit, preCount, box]

lemma harmonic_nn (S : Set ℕ) (N : ℕ) : 0 ≤ harmonic S N :=
  sum_nonneg fun _ _ => div_nonneg (hit_nn _ _) (den_pos _).le

lemma log_tendsto : Tendsto (fun N => log (pt N)) atTop atTop :=
  tendsto_log_atTop.comp (tendsto_atTop_mono
    (fun n : ℕ => show (n:ℝ) ≤ pt n by unfold pt; linarith) tendsto_natCast_atTop_atTop)

lemma abel (f : ℕ → ℝ) (D : ℝ) (h : ∀ n, 0 ≤ (∑ i ∈ range n, f i) + D) (n : ℕ) :
    ((∑ i ∈ range n, f i) + D) / den n - D/2 ≤ ∑ i ∈ range n, f i / den i := by
  induction n with
  | zero => simp [den]
  | succ n ih =>
    have hd : den n ≤ den (n+1) := by unfold den; push_cast; linarith
    have hh := div_le_div_of_nonneg_left (h (n+1)) (den_pos n) hd
    rw [sum_range_succ, sum_range_succ]
    rw [sum_range_succ] at hh
    simp only [add_div] at hh ih ⊢
    linarith

lemma density_margin {S : Set ℕ} {d : ℝ} (hd : d < S.lowerDensity) :
    ∀ᶠ n in atTop, d*n ≤ preCount S n := by
  have hn : ∀ᶠ n in atTop, 0 ≤ S.partialDensity Set.univ n := Eventually.of_forall fun n => by
    rw [partial_eq]
    exact div_nonneg (preCount_nn _ _) (Nat.cast_nonneg _)
  have he := eventually_lt_of_lt_liminf hd (isBoundedUnder_of_eventually_ge hn)
  filter_upwards [he, eventually_gt_atTop 0] with n hn' hp
  rw [partial_eq] at hn'
  exact ((lt_div_iff₀ (by positivity : 0 < (n:ℝ))).mp hn').le

lemma harmonic_lower {S : Set ℕ} {d : ℝ} (hd : d < S.lowerDensity) (hp : 0 ≤ d) :
    ∃ B : ℝ, ∀ N, d * log (pt N) - B ≤ harmonic S N := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 (density_margin hd)
  let f := fun i => hit S i - d
  have hb (n : ℕ) : 0 ≤ (∑ i ∈ range n, f i) + d*T := by
    simp only [f, sum_sub_distrib, sum_hit, sum_const, card_range, nsmul_eq_mul]
    by_cases h : T ≤ n
    · linarith [hT n h, show 0 ≤ d*T by positivity]
    · have h' : (n:ℝ) ≤ T := by exact_mod_cast (not_le.mp h).le
      linarith [mul_le_mul_of_nonneg_left h' hp, preCount_nn S n]
  refine ⟨d + d*T/2, fun N => ?_⟩
  have ha := abel f (d*T) hb N
  have hn := div_nonneg (hb N) (den_pos N).le
  have he : ∑ i ∈ range N, f i / den i =
      harmonic S N - d * ∑ i ∈ range N, 1 / den i := by
    rw [harmonic, Finset.mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun s _ => ?_
    unfold f
    ring
  rw [he] at ha
  linarith only [hn, ha, mul_le_mul_of_nonneg_left (harmonic_ge N) hp]

def LogUpper (f : ℕ → ℝ) (a : ℝ) :=
  ∀ b : ℝ, a < b → ∀ᶠ N in atTop, f N ≤ b * log (pt N)

lemma LogUpper.limsup {f : ℕ → ℝ} {a : ℝ} (h : LogUpper f a) (hn : ∀ n, 0 ≤ f n) :
    atTop.limsup (fun n => f n / log (pt n)) ≤ a := by
  by_contra! h'
  obtain ⟨b,hb,hb'⟩ := exists_between h'
  have hg : ∀ᶠ n in atTop, f n / log (pt n) ≤ b := by
    filter_upwards [h b hb, log_tendsto.eventually_gt_atTop 0] with n he ht
    exact (div_le_iff₀ ht).mpr he
  have hl : ∀ᶠ n in atTop, 0 ≤ f n / log (pt n) :=
    Eventually.of_forall fun n => div_nonneg (hn _) (log_nonneg (pt_ge n))
  exact hb'.not_ge (limsup_le_of_le
    (isBoundedUnder_of_eventually_ge hl).isCoboundedUnder_le hg)

lemma LogUpper.compare {f : ℕ → ℝ} {a d B : ℝ} (h : LogUpper f a)
    (hl : ∀ N, d * log (pt N) - B ≤ f N) : d ≤ a := by
  by_contra! h'
  obtain ⟨b,hb,hb'⟩ := exists_between h'
  obtain ⟨n,hn,ht⟩ := ((h b hb).and (log_tendsto.eventually_gt_atTop (B/(d-b)))).exists
  have he := (div_lt_iff₀ (by linarith : 0 < d-b)).mp ht
  linarith [hl n]

lemma LogUpper.density {S : Set ℕ} {a : ℝ} (h : LogUpper (harmonic S) a)
    (ha : 0 ≤ a) : S.lowerDensity ≤ a := by
  by_contra! h'
  obtain ⟨d,hd,hd'⟩ := exists_between h'
  obtain ⟨_,hB⟩ := harmonic_lower hd' (ha.trans hd.le)
  exact hd.not_ge (h.compare hB)

end Erdos749
