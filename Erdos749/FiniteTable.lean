import Erdos749.FinitePad

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.FiniteTest

/-!
Exact finite test for the Formal Conjectures proposition. Both the
coefficient cap and the cumulative number of holes are tested at every
positive prefix below the horizon. No real numbers occur in a test.
-/

variable {k C M N : ℕ} {A : Set ℕ}

def test (k C N : ℕ) :=
  ∃ F ∈ (range N).powerset, ∀ n ∈ range N,
    ways F F n ≤ C ∧ k*(holes F (n+1)).card ≤ n+1

def dense (k : ℕ) (A : Set ℕ) :=
  ∀ n, k*(box (A+A)ᶜ (n+1)).card ≤ n+1

lemma test_of_infinite (hc : limited A C) (hd : dense k A) (N : ℕ) :
    test k C N := by
  refine ⟨box A N,mem_powerset.mpr (box_range _ _),?_⟩
  intro n hn
  obtain ⟨h₁,h₂⟩ := clipped A (mem_range.mp hn)
  rw [h₁,h₂]
  exact ⟨hc n,hd n⟩

theorem at_fixed_cost : (∀ N, test k C N) ↔ ∃ A, limited A C ∧ dense k A := by
  constructor
  · intro h
    obtain ⟨A,hA⟩ := realize (fun n r z => r ≤ C ∧ k*z ≤ n+1) (by
      intro N
      obtain ⟨F,_,hF⟩ := h N
      exact ⟨F, fun n hn => hF n (mem_range.mpr hn)⟩)
    exact ⟨A, fun n => (hA n).1,fun n => (hA n).2⟩
  · rintro ⟨A,hc,hd⟩
    exact test_of_infinite hc hd

lemma dense.lower (hd : dense k A) (hk : 0 < k) :
    1-1/(k:ℝ) ≤ (A+A).lowerDensity := by
  apply lower_from_partial
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [partial_eq,le_div_iff₀ (by positivity)]
  cases n with
  | zero => omega
  | succ n => exact (holes_iff hk _ _).mp (hd n)

/-- The only infinite quantifiers left are the precision, cap and
horizon. The cap may depend on the precision but not the horizon. -/
theorem finite_iff : erdos_749 ↔ ∀ k > 0, ∃ C, ∀ N, test k C N := by
  constructor
  · intro h k hk
    have hu : (0:ℝ) < 1/k := by positivity
    obtain ⟨A,ha,hb⟩ := h ((1/k)/2) (half_pos hu)
    obtain ⟨C,hc⟩ := bounded_iff.mp hb
    have hl : (1-1/(k:ℝ)) < (A+A).lowerDensity := by linarith
    obtain ⟨T,ht⟩ := eventually_atTop.mp (density_margin hl)
    refine ⟨C+3*T,test_of_infinite (hc.pad T) ?_⟩
    intro n
    exact pad_coverage A (fun hn => (holes_iff hk _ _).mpr (ht _ hn))
  · intro h ε hε
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨C,hC⟩ := h (n+1) (Nat.succ_pos _)
    obtain ⟨A,hc,hd⟩ := at_fixed_cost.mp hC
    refine ⟨A,le_trans ?_ (hd.lower (Nat.succ_pos _)),bounded_iff.mpr ⟨C,hc⟩⟩
    rw [Nat.cast_add_one]
    exact sub_le_sub_left hn.le _

/-- A disproof needs one precision at which every cap fails on
some finite horizon; the horizon may depend on the cap. -/
theorem negation_iff : ¬ erdos_749 ↔ ∃ k > 0, ∀ C, ∃ N, ¬ test k C N := by
  rw [finite_iff]
  push Not
  rfl

end Erdos749.FiniteTest
