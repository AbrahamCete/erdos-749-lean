import Erdos749.EstuaryDensity

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice Narrows
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

abbrev Collection := (ℕ → ℕ) → Set ℕ

/-- All schedules share one complete superset, one cap coefficient and
one size coefficient, chosen before any density or size requirement. -/
structure Shared (S : Set ℕ) (T : Collection) (D : ℝ) (H : ℕ) : Prop where
  positive : 0 < D
  cost : 0 < H
  complete : ∀ t : ℕ, t ∈ S+S
  bound : ∀ᶠ N : ℕ in atTop, ∀ t ≤ N, (sumRep S t:ℝ) ≤ D*squared (log N)
  inside : ∀ w, T w ⊆ S
  nested : Monotone T
  price : ∀ w N M, (∀ n, 4^n ≤ N → H*w n ≤ M) → preCount (T w) N ≤ (M:ℝ)*√N
  regular : ∀ w k, 1 ≤ k → (∀ᶠ n in atTop, k ≤ w n) →
    ∀ᶠ j in atTop, Periodic (T w + T w) (shade k) j

theorem universal : ∃ S T D H, Shared S T D H := by
  obtain ⟨K,A,ha⟩ := Shoal.roof
  obtain ⟨C,b₀,B,hs⟩ := Narrows.flexible
  obtain ⟨L,hL⟩ := Shoal.tariff b₀ B
  obtain ⟨F,hf⟩ := assemble ha hs hL
  obtain ⟨S,D,hv,hD,hc,hp⟩ := padded ha hf hL.pos hs.bpos hs.Bpos
  refine ⟨S,fun w => garden w A F,D,384*C*K,hD,?_,hc,hp,?_,?_,?_,?_⟩
  · have := hs.cpos
    have := ha.pos
    positivity
  · exact fun w => (garden_village w A F).trans hv
  · exact fun _ _ h => garden_mono h A F
  · exact fun _ _ _ h => thin ha hf h
  exact fun _ _ hk hw => periods ha hf hk hw

variable {S A : Set ℕ} {T : Collection} {D : ℝ} {w : ℕ → ℕ}

lemma inherits (h : A ⊆ S) (t : ℕ) : sumRep A t ≤ sumRep S t := by
  rw [sumRep_eq,sumRep_eq]
  apply card_le_card
  intro p hp
  obtain ⟨hm,hx,hy⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hm,h hx,h hy⟩

lemma Shared.pace (h : Shared S T D H) (w : ℕ → ℕ) : Pace (T w) squared :=
  ⟨D,h.positive,h.bound.mono fun N hN =>
    (Nat.cast_le.mpr (inherits (h.inside w) N)).trans (hN N le_rfl)⟩

lemma Shared.loss (h : Shared S T D H) (hk : 1 ≤ k) (hw : ∀ᶠ n in atTop, k ≤ w n) :
    1-2*shade k ≤ (T w + T w).lowerDensity :=
  ordinary (exp_pos _) (h.regular w k hk hw)

lemma Shared.size (h : Shared S T D H) (k N : ℕ) :
    preCount (T fun _ => k) N ≤ (H:ℝ)*k*√N := by
  simpa only [Nat.cast_mul] using h.price (fun _ => k) N (H*k) (fun _ _ => le_rfl)

/-- One nested chain of square-root sets with a Gaussian bound on
the ordinary missing density. The cap holds even on their common
complete superset. -/
theorem nested :
    ∃ (S : Set ℕ) (U : ℕ → Set ℕ) (D : ℝ) (H : ℕ),
      0 < D ∧ 0 < H ∧ (∀ t : ℕ, t ∈ S+S) ∧
      (∀ᶠ N : ℕ in atTop, ∀ t ≤ N, (sumRep S t:ℝ) ≤ D*squared (log N)) ∧
      Monotone U ∧ (∀ k, U k ⊆ S) ∧
      (∀ k N : ℕ, preCount (U k) N ≤ (H:ℝ)*k*√N) ∧
      ∀ k : ℕ, 1 ≤ k → 1-2*exp (-(k:ℝ)^2) ≤ (U k + U k).lowerDensity := by
  obtain ⟨S,T,D,H,h⟩ := universal
  exact ⟨S,fun k => T fun _ => k,D,H,h.positive,h.cost,h.complete,h.bound,
    fun _ _ hk => h.nested (fun _ => hk),fun _ => h.inside _,h.size,
    fun _ hk => h.loss hk (Eventually.of_forall fun _ => le_rfl)⟩

end Erdos749.Estuary
