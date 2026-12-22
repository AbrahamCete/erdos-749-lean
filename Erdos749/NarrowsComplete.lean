import Erdos749.NarrowsVillage

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Roof roof attic lifts Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {R : Plate l} {F : Fleet} {A : Set ℕ} {b₀ B : ℝ}
  {W : Finset (Word (desk n).width)}

open FiniteTest
set_option exponentiation.threshold 1024

lemma village_fills (ha : Roof K A) (hf : Coherent A K C L b₀ B F) :
    ∀ᶠ t : ℕ in atTop, t ∈ village A F + village A F := by
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ready K L B)
  filter_upwards [eventually_ge_atTop (3*4^(2*(M+1)))] with t ht
  have he : 4^(2*(M+1)) ≤ t/3 := by omega
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 4) he
  let i := Nat.log 4 (t/3)
  obtain ⟨n,sn,hn,hi,hu⟩ := start_exists i (by unfold i;omega)
  have hn' : M ≤ n := by
    have hh := epoch_gt i
    rw [pow_succ] at hh
    change 2*(M+1) ≤ i at hl
    omega
  have hlo : 3*4^n ≤ t := by
    have hne := ne_of_gt (lt_of_lt_of_le (by positivity : 0 < 4^(2*(M+1))) he)
    have := (Nat.pow_le_pow_right (by decide : 0 < 4) hi).trans (Nat.pow_log_le_self _ hne)
    omega
  have hhi : t < 3*4^(n+run n) := by
    have := (Nat.lt_pow_succ_log_self (by decide : 1 < 4) (t/3)).trans_le
      (Nat.pow_le_pow_right (by decide) hu)
    omega
  obtain ⟨x,hx,y,hy,hs⟩ := house_fill ha (hf.at_start (hM n hn') sn).cover hlo hhi
  exact Set.mem_add.mpr ⟨x,⟨n,hx⟩,y,⟨n,hy⟩,hs⟩

lemma padded (ha : Roof K A) (hf : Coherent A K C L b₀ B F)
    (hL : 0 < L) (hb : 0 < b₀) (hB : 0 < B) :
    ∃ (S : Set ℕ) (D : ℝ), village A F ⊆ S ∧ 0 < D ∧ (∀ t : ℕ, t ∈ S + S) ∧
      ∀ᶠ N : ℕ in atTop, ∀ t ≤ N, (sumRep S t:ℝ) ≤ D * squared (log N) := by
  have hv := village_fills ha hf
  obtain ⟨T,hT⟩ := eventually_atTop.1 hv
  let D := 3*(2*feeTotal K C L b₀)*2^261
  have hd : 0 < D := by have := fee_pos hL hb K C; unfold D;positivity
  refine ⟨pad T (village A F),(1+2*T)*D,fun _ h => Or.inl h,by positivity,fun t => ?_,?_⟩
  · rcases lt_or_ge t T with ht|ht
    · exact pad_full _ ht
    exact pad_sum _ _ (hT t ht)
  have hh : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hv,hh.eventually (eventually_ge_atTop (exp 2))] with N hN hlog
  have hp : ∀ t ≤ N, (sumRep (village A F) t:ℝ) ≤ D * squared (log N) :=
    fun t ht => village_paid ha hf hL hb hB hlog ht
  have h1 : (1:ℝ) ≤ D * squared (log N) := by
    apply le_trans _ (hp N le_rfl)
    exact_mod_cast (show 1 ≤ sumRep (village A F) N from sumRep_pos.mpr hN)
  intro t ht
  apply (Nat.cast_le.mpr (Keel.pad_bound (village A F) T t)).trans
  push_cast
  linarith only [hp t ht,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) T)]

/-- One complete basis. All target prefixes are controlled simultaneously
without any residual log-log-log factor. -/
theorem prefixes :
    ∃ (S : Set ℕ) (D : ℝ), 0 < D ∧ (∀ t : ℕ, t ∈ S + S) ∧
      ∀ᶠ N : ℕ in atTop, ∀ t ≤ N, (sumRep S t:ℝ) ≤ D * squared (log N) := by
  obtain ⟨K,A,ha⟩ := roof
  obtain ⟨C,b₀,B,hs⟩ := flexible
  obtain ⟨L,hL⟩ := Shoal.tariff b₀ B
  obtain ⟨F,hf⟩ := assemble ha hs hL
  obtain ⟨S,D,_,hD,hc,hp⟩ := padded ha hf hL.pos hs.bpos hs.Bpos
  exact ⟨S,D,hD,hc,hp⟩

/-- A complete additive basis at rate
`O(log t / (log log t)^2)`. -/
theorem complete :
    ∃ S : Set ℕ, (∀ t : ℕ, t ∈ S + S) ∧ Pace S squared := by
  obtain ⟨S,D,hD,hc,hp⟩ := prefixes
  exact ⟨S,hc,D,hD,hp.mono (fun _ h => h _ le_rfl)⟩

/-- An explicit asymptotic upper order on the least cap passing the anchored
table, even if the allowed number of holes is zero. -/
theorem table :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
      FiniteTest.test k ⌈K * squared (log N)⌉₊ N := by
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

end Erdos749.Narrows
