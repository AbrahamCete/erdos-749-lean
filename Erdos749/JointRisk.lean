import Erdos749.JointMissing

open Finset Real AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Joint

/-! Cost of violating any one of a specified list of constraints,
including those in the initial segment where vertices are forced. -/

variable {n d s N r : ℕ} {f : Finset ℕ → ℝ} {T : Finset ℕ}

def depth (d s r : ℕ) := 2*(d+s+r+3)
def draw (d s r : ℕ) := envelope (floorSize (depth d s r))
def valid (d s r : ℕ) (T F : Finset ℕ) := ∀ n ∈ T, good (depth d s r) n F
def leak (d s r : ℕ) (n) (f : Finset ℕ → ℝ) (F : Finset ℕ) :=
  if good (depth d s r) n F then 0 else |f F|
def loss (d s r : ℕ) (T) (f : Finset ℕ → ℝ) (F : Finset ℕ) :=
  if valid d s r T F then 0 else |f F|

lemma cap_formula (d s r) : cap (depth d s r) = 1060*(d+s+r)+4307 := by
  rw [cap_eq,depth]; omega

lemma seed (s r : ℕ) (f : Finset ℕ → ℝ) (hn : n < N)
    (hi : n < floorSize (depth d s r)) :
    (draw d s r).E (range N) (leak d s r n f) = 0 := by
  apply sum_eq_zero
  intro F _
  by_cases hw : (draw d s r).wt (range N) F = 0
  · rw [hw,zero_mul]
  have hg := seed_good hi (full_weight (by omega : 0 < N) (by omega) hw) (full_weight hn hi hw)
  rw [leak,ite_eq_left hg,mul_zero]

theorem single (s r : ℕ) (h : Cube n d f) (hn : n < N) :
    2^(s+r+3) * (draw d s r).E (range N) (leak d s r n f) ≤
    3 * (draw d s r).E (range N) (fun F => |f F|) := by
  let D := depth d s r
  let M := floorSize D
  let b := draw d s r
  by_cases hi : n < M
  · rw [seed s r f hn hi,mul_zero]
    exact mul_nonneg (by norm_num) (b.nonneg (fun _ => abs_nonneg _))
  have hl : 8*((d:ℝ)+(↑(s+r+3:ℕ):ℝ)+1) ≤ b.total n := by
    refine le_trans ?_ (lower_total D n (le_of_not_gt hi))
    unfold D depth
    push_cast
    linarith
  have hb := missing b h hl hn
  have ht := top_charge b (M := M) (d := d) h (by positivity : 0 ≤ (2:ℝ)^M)
    (dilute b (upper_total M n)) hn (fun _ => envelope_third) (fun _ => envelope_quarter)
  have he : b.E (range N) (leak d s r n f) ≤ b.E (range N)
      (fun F => miss n f F + high (bound M d) n f F) := by
    apply b.mono
    intro F
    have hg (hx : 0 < count n F) (hy : count n F ≤ bound M d) : good (depth d s r) n F := by
      apply count_good ⟨hx,hy.trans ?_⟩
      change bound M d ≤ bound M D
      unfold bound D depth; omega
    have hh : hits n F = ∅ ↔ count n F = 0 := card_eq_zero.symm
    simp only [leak,miss,high,hh]
    have := abs_nonneg (f F)
    split_ifs <;> first | linarith | exact False.elim (by apply ‹¬good _ _ _›; exact hg (by omega) (by omega))
  rw [Coin.add] at he
  have hu : 2^(s+r+3)*b.E (range N) (high (bound M d) n f) ≤
      b.E (range N) (fun F => |f F|) := by
    apply le_trans _ (ht.trans (b.mono _ (by
      intro F; unfold safe; split; exact le_rfl; exact abs_nonneg _)))
    apply mul_le_mul_of_nonneg_right
    · exact pow_le_pow_right₀ (by norm_num) (by unfold M D floorSize depth; omega)
    · apply b.nonneg
      intro F; unfold high; split <;> positivity
  change 2^(s+r+3) * b.E _ _ ≤ 3*b.E _ _
  linarith only [mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2:ℝ)^(s+r+3)),hb,hu]

lemma loss_le (d s r) (T) (f) (F) : loss d s r T f F ≤ ∑ n ∈ T, leak d s r n f F := by
  have hp (n) (_ : n ∈ T) : 0 ≤ leak d s r n f F := by unfold leak; split <;> positivity
  by_cases hg : valid d s r T F
  · rw [loss,ite_eq_left hg]
    exact sum_nonneg hp
  unfold valid at hg
  push Not at hg
  obtain ⟨n,hn,hh⟩ := hg
  apply le_trans _ (single_le_sum hp hn)
  rw [leak,ite_eq_right hh]
  unfold loss; split <;> first | exact le_rfl | positivity

theorem union_bound (r : ℕ) (ht : T ⊆ range N) (hs : T.card ≤ 2^s)
    (h : ∀ n ∈ T, Cube n d f) :
    (2^r+1) * (draw d s r).E (range N) (loss d s r T f) ≤
      (draw d s r).E (range N) (fun F => |f F|) := by
  let b := draw d s r
  have he := b.mono (range N) (loss_le d s r T f)
  rw [Coin.sum _ _ _ (fun n => leak d s r n f)] at he
  have hu : 2^(s+r+3) * b.E (range N) (loss d s r T f) ≤
      (2:ℝ)^s * (3*b.E (range N) (fun F => |f F|)) := by
    apply le_trans (mul_le_mul_of_nonneg_left he (by positivity))
    rw [Finset.mul_sum]
    apply le_trans (sum_le_sum (fun n hn => single s r (h n hn) (mem_range.mp (ht hn))))
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
      (mul_nonneg (by norm_num) (b.nonneg (fun _ => abs_nonneg _)))
  have hp : 0 ≤ b.E (range N) (loss d s r T f) :=
    b.nonneg fun _ => by unfold loss; split <;> positivity
  have hr : (1:ℝ) ≤ 2^r := one_le_pow₀ (by norm_num)
  rw [pow_add,pow_add] at hu
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^s)
  change 2^s*((2^r+1)*b.E _ _) ≤ 2^s*b.E _ _
  linarith only [hu,mul_le_mul_of_nonneg_right hr
    (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^s) hp),mul_nonneg (by positivity : 0 ≤ (2:ℝ)^s) hp]

end Erdos749.Moment.Joint
