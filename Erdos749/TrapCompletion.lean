import Erdos749.FiniteGuards
import Erdos749.TrapWrap

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

open Lift
variable {p : ℕ} [Fact p.Prime] {L : Slopes p}

/-!
Preserving the lower density, not just its positivity, is crucial:
a large dilation alone would lose the precision in the question.
-/

theorem extend_density (F : Finset ℕ) (L : Slopes p) (A : Set ℕ) :
    (A+A).lowerDensity ≤ (extend F L A + extend F L A).lowerDensity := by
  let V := extend F L A + extend F L A
  by_contra! h
  obtain ⟨r,hr,hr'⟩ := exists_between (show V.lowerDensity < (A+A).lowerDensity from h)
  obtain ⟨t,ht,ht'⟩ := exists_between hr
  have hr₀ : 0 ≤ r := (lower_nn V).trans hr.le
  let q := modulus p
  have hq : 0 < q := mod_pos
  obtain ⟨i,hi⟩ := eventually_atTop.mp (density_margin hr')
  have hd : 0 < r-t := sub_pos.mpr ht'
  apply ht.not_ge
  apply lower_from_partial
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (i*q),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((r+3)*q/(r-t))] with N hn hu hs
  rw [partial_eq,le_div_iff₀ (by positivity)]
  have he := hi _ ((Nat.le_div_iff_mul_le hq).mpr hu)
  have hv : r * (N/q:ℕ) * q ≤ preCount V N + 3*q :=
    (mul_le_mul_of_nonneg_right he (Nat.cast_nonneg _)).trans (transfer F L A N)
  have hw : (N:ℝ) ≤ (q:ℝ)*((N/q:ℕ)+1) := by
    exact_mod_cast (Nat.lt_mul_div_succ N hq).le
  linarith only [hv,mul_le_mul_of_nonneg_left hw hr₀,(div_le_iff₀ hd).mp hs]

/-- Every prescribed finite history, no change of precision. The new
self budget is independent of the history and its length. -/
theorem complete_prefix (ha : ∀ n, sumRep A n ≤ k) (hc : 144*k+48 ≤ c)
    (hf : F ⊆ range N) (hh : ∀ n, ways F F n ≤ c) :
    ∃ B : Set ℕ, box B N = F ∧ (∀ n, sumRep B n ≤ c) ∧
      (A+A).lowerDensity ≤ (B+B).lowerDensity := by
  obtain ⟨p,hp,hp'⟩ := Nat.exists_infinite_primes (8+N)
  let _ : Fact p.Prime := ⟨hp'⟩
  obtain ⟨L⟩ := slopes_exist (by omega : 7 < p)
  exact ⟨extend F L A,extend_freeze hf (by omega),
    extend_cap hf (by omega) hc hh ha,extend_density F L A⟩

def good (c : ℕ) (d : ℝ) :=
  {x : Space c | d ≤ (sequence x + sequence x).lowerDensity}

def writeSet (A : Set ℕ) (n : ℕ) := decide (n ∈ A)

@[simp] lemma decode_writeSet (A : Set ℕ) : decode (writeSet A) = A := by
  ext
  simp [decode,writeSet]

def nameOf (ha : ∀ n, sumRep A n ≤ c) : Space c :=
  ⟨writeSet A,by intro n; rw [decode_writeSet]; exact ha _⟩

@[simp] lemma name_eq (ha : ∀ n, sumRep A n ≤ c) : sequence (nameOf ha) = A := decode_writeSet _

theorem dense_completions {d : ℝ} (hd : d ≤ (A+A).lowerDensity)
    (ha : ∀ n, sumRep A n ≤ k) (hc : 144*k+48 ≤ c) : Dense (good c d) := by
  intro x
  have hh (N : ℕ) := complete_prefix ha hc (box_range _ _) (fragment x N)
  choose B hf hb hg using hh
  let y (N : ℕ) : Space c := nameOf (hb N)
  have ht : Tendsto y atTop (nhds x) := by
    rw [tendsto_subtype_rng,tendsto_pi_nhds]
    intro i
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop i] with N hn
    change decide (i ∈ B N) = x.val i
    have hh := Finset.ext_iff.mp (hf N) i
    simp [mem_box,hn,sequence,decode] at hh
    simp [hh]
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun N => ?_)
  change d ≤ (sequence (nameOf (hb N)) + sequence (nameOf (hb N))).lowerDensity
  rw [name_eq]
  exact hd.trans (hg N)

end Erdos749.Trap
