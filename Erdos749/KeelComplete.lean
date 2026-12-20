import Erdos749.KeelBasis
import Erdos749.FiniteTable

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Keel
open Trellis Harbor Splice Timber Page

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


open Jetty (Ready Near indices index_mem pivot pivot_good crossing gate rung stop hops firstTilt
  laterTilt priceFactor chance charge toll levy)

open scoped Pointwise
open FiniteTest Packets

lemma pad_bound (A : Set ℕ) (T n : ℕ) :
    sumRep (pad T A) n ≤ sumRep A n + 2*T := by
  let D := box A (n+1)
  have he : box (pad T A) (n+1) ⊆ D ∪ range T := by
    intro i hi
    obtain ⟨hl,hu⟩ := mem_box.mp hi
    rcases hu with hu|hu
    · exact mem_union_left _ (mem_box.mpr ⟨hl,hu⟩)
    exact mem_union_right _ (mem_range.mpr hu)
  rw [← (clipped _ (by omega : n < n+1)).1]
  apply (ways_mono he he _).trans
  apply (ways_union_left _ _ _ _).trans
  apply (Nat.add_le_add (ways_union _ _ _ _) le_rfl).trans
  have hh (S : Finset ℕ) : ways (range T) S n ≤ T :=
    (ways_card_left _ _ _).trans_eq (card_range _)
  have hd : ways D D n = sumRep A n := (clipped A (by omega : n < n+1)).1
  rw [ways_comm D (range T),hd]
  linarith only [hh D,hh (D ∪ range T)]

/-- Finite initial padding does not change the order of the pointwise bound. -/
theorem complete :
    ∃ A : Set ℕ, (∀ t : ℕ, t ∈ A + A) ∧ Pace A refined := by
  obtain ⟨A,hc,K,hK,hp⟩ := basis
  obtain ⟨T,hT⟩ := eventually_atTop.1 hc
  refine ⟨pad T A,fun t => ?_, (1+2*T)*K, by positivity, ?_⟩
  · rcases lt_or_ge t T with ht|ht
    · exact pad_full A ht
    exact pad_sum T A (hT t ht)
  filter_upwards [hp,hc] with t ht he
  have hh : (1:ℝ) ≤ sumRep A t := by
    exact_mod_cast (show 1 ≤ sumRep A t from sumRep_pos.mpr he)
  apply (Nat.cast_le.mpr (pad_bound A T t)).trans
  push_cast
  linarith only [ht,mul_le_mul_of_nonneg_left (hh.trans ht) (Nat.cast_nonneg (α:=ℝ) T)]

lemma rising {x y : ℝ} (hx : exp 2 ≤ x) (hxy : x ≤ y) : refined x ≤ refined y := by
  have xp := (exp_pos _).trans_le hx
  have yp := xp.trans_le hxy
  have hl := (le_log_iff_exp_le xp).mpr hx
  have hr := log_le_log xp hxy
  have hu : 0 < log x := by linarith
  have hv := hu.trans_le hr
  have ht := log_le_sub_one_of_pos (div_pos (sqrt_pos.2 yp) (sqrt_pos.2 xp))
  rw [log_div (sqrt_pos.2 yp).ne' (sqrt_pos.2 xp).ne',
    log_sqrt yp.le, log_sqrt xp.le, le_sub_iff_add_le, le_div_iff₀ (sqrt_pos.2 xp)] at ht
  have hh : √x * log y ≤ √y * log x := by
    nlinarith only [ht,mul_nonneg (sub_nonneg.mpr (sqrt_le_sqrt hxy)) (sub_nonneg.mpr hl)]
  have he := pow_le_pow_left₀ (mul_nonneg (sqrt_nonneg _) hv.le) hh 2
  rw [mul_pow,mul_pow, sq_sqrt xp.le, sq_sqrt yp.le] at he
  rw [refined, refined, div_le_div_iff₀ (by positivity) (by positivity),
    mul_right_comm x, mul_right_comm y]
  exact mul_le_mul he (pow_le_pow_left₀ (log_nonneg (by linarith)) (log_le_log hu hr) _)
    (sq_nonneg _) (by positivity)

/-- The same infinite set can be clipped at every horizon; one ceiling works
simultaneously at all target prefixes up to that horizon. -/
theorem prefixes :
    ∃ (A : Set ℕ) (K : ℝ), 0 < K ∧ (∀ t : ℕ, t ∈ A + A) ∧
      ∀ᶠ N : ℕ in atTop, ∀ t ≤ N, (sumRep A t:ℝ) ≤ K * refined (log N) := by
  obtain ⟨A,hc,K,hK,hp⟩ := complete
  have hh : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T,hT⟩ := eventually_atTop.1
    ((hp.and (hh.eventually (eventually_ge_atTop (exp 2)))).and (eventually_gt_atTop 0))
  refine ⟨A,((T:ℝ)+1)*K,by positivity,hc,?_⟩
  filter_upwards [eventually_ge_atTop T] with N hN
  have h1 : (1:ℝ) ≤ K * refined (log N) := by
    exact (by exact_mod_cast (show 1 ≤ sumRep A N from sumRep_pos.mpr (hc _)) :
      (1:ℝ) ≤ sumRep A N).trans (hT N hN).1.1
  intro t ht
  rw [mul_assoc]
  rcases lt_or_ge t T with hl|hl
  · have hs : sumRep A t ≤ T := by
      rw [sumRep_eq]
      exact (card_filter_le _ _).trans ((Nat.card_antidiagonal t).le.trans hl)
    exact (Nat.cast_le.mpr hs).trans ((le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) h1))
  obtain ⟨⟨he,hg⟩,hp'⟩ := hT t hl
  have hw := log_le_log (by exact_mod_cast hp' : (0:ℝ) < t) (Nat.cast_le.mpr ht)
  exact (he.trans (mul_le_mul_of_nonneg_left (rising hg hw) hK.le)).trans
    (le_mul_of_one_le_left (zero_le_one.trans h1) (by linarith [Nat.cast_nonneg (α:=ℝ) T]))

/-- An explicit asymptotic upper order on the least cap passing the anchored
table, even if the allowed number of holes is zero. -/
theorem table :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      FiniteTest.test k ⌈K * refined (log N)⌉₊ N := by
  obtain ⟨A,K,hK,hc,hp⟩ := prefixes
  refine ⟨K,hK,?_⟩
  filter_upwards [hp] with N hN
  intro k
  refine ⟨box A N,mem_powerset.mpr (box_range _ _),?_⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := clipped A (mem_range.mp ht)
  rw [h₁,h₂]
  have hh : box (A+A)ᶜ (t+1) = ∅ := by ext i; simp [hc]
  rw [hh,card_empty,mul_zero]
  exact ⟨Nat.cast_le (α:=ℝ) |>.mp ((hN t (mem_range.mp ht).le).trans (Nat.le_ceil _)),
    Nat.zero_le _⟩

end Erdos749.Keel
