import Erdos749.TrellisBasis

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped Pointwise
open Submodule Module
variable {d : ℕ} {S T : Finset (Fin d)} {j : Fin d → Fin d} {i k a b : Fin d}

/-- Row and column indices both start at one in the exponents. -/
def power (a i : Fin d) : ℕ := 2 ^ ((i.val + 1) * (2 * (a.val + 1)))

def degree (d : ℕ) : ℕ := 2 ^ (d * (2 * d))

lemma power_pos (a i : Fin d) : 0 < power a i := by unfold power; positivity

lemma power_even (a i : Fin d) : Even (power a i) := by
  let t := (i.val + 1) * (2 * (a.val + 1))
  have ht : 0 < t := by unfold t; positivity
  change Even (2 ^ t)
  rw [← Nat.sub_add_cancel ht, pow_succ]
  exact ⟨_, mul_two _⟩

lemma power_le (a i : Fin d) : power a i ≤ degree d := by
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  exact Nat.mul_le_mul i.isLt (Nat.mul_le_mul_left _ a.isLt)

lemma power_lt (h : a < b) : power a i < power b i := by
  apply Nat.pow_lt_pow_right (by decide : 1 < 2)
  exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

lemma assignment (h : S.card ≤ T.card) :
    ∃ j : Fin d → Fin d, StrictMonoOn j S ∧ ∀ i ∈ S, j i ∈ T := by
  let f := (S.orderIsoOfFin rfl).symm
  let g := T.orderEmbOfCardLe h
  refine ⟨fun i => if hi : i ∈ S then g (f ⟨i, hi⟩) else i, ?_, ?_⟩
  · intro i hi k hk hik
    simp only [SetLike.mem_coe] at hi hk
    simp only [dite_eq_left hi, dite_eq_left hk]
    exact g.strictMono (f.strictMono (show (⟨i, hi⟩ : S) < ⟨k, hk⟩ from hik))
  · intro i hi
    simp only [dite_eq_left hi]
    exact T.orderEmbOfCardLe_mem h _

def slope (S : Finset (Fin d)) (j : Fin d → Fin d) (t : ℕ) : ℕ :=
  2 * (S.filter fun i => i.val ≤ t).sup (fun i => (j i).val + 1) + 1

def height (S : Finset (Fin d)) (j : Fin d → Fin d) (i : Fin d) : ℕ :=
  ∑ t ∈ Ico i.val d, slope S j t

def mass (S : Finset (Fin d)) (j : Fin d → Fin d) (i : Fin d) : ℕ :=
  2 ^ height S j i

lemma height_diff (h : i < k) :
    height S j i = (∑ t ∈ Ico i.val k.val, slope S j t) + height S j k := by
  have h₁ := sum_range_add_sum_Ico (slope S j) i.isLt.le
  have h₂ := sum_range_add_sum_Ico (slope S j) k.isLt.le
  have h₃ := sum_range_add_sum_Ico (slope S j) (show i.val ≤ k.val from h.le)
  unfold height
  omega

lemma height_lt (h : i < k) : height S j k < height S j i := by
  rw [height_diff h]
  have pos : 0 < ∑ t ∈ Ico i.val k.val, slope S j t :=
    Finset.sum_pos (fun _ _ => by unfold slope; omega) ⟨i.val, mem_Ico.mpr ⟨le_rfl, h⟩⟩
  omega

lemma mass_pos (i : Fin d) : 0 < mass S j i := by unfold mass; positivity

lemma mass_lt (h : i < k) : mass S j k < mass S j i :=
  Nat.pow_lt_pow_right (by decide) (height_lt h)

lemma high_slope (hi : i ∈ S) {t : ℕ} (ht : i.val ≤ t) :
    2 * ((j i).val + 1) < slope S j t := by
  have hh := le_sup (s := S.filter fun i => i.val ≤ t) (f := fun i => (j i).val + 1) (mem_filter.mpr ⟨hi, ht⟩)
  unfold slope
  omega

lemma low_slope (hj : StrictMonoOn j S) (hi : i ∈ S) {t : ℕ} (ht : t < i.val) :
    slope S j t < 2 * ((j i).val + 1) := by
  have hh : (S.filter fun i => i.val ≤ t).sup (fun i => (j i).val + 1) ≤ (j i).val := by
    apply Finset.sup_le
    intro k hk
    obtain ⟨hks, hkt⟩ := mem_filter.mp hk
    exact hj hks hi (show k < i from hkt.trans_lt ht)
  unfold slope
  omega


lemma step_sum (i k : Fin d) (h : i < k) (B : ℕ) :
    (∑ _ ∈ Ico i.val k.val, B) + (i.val+1) * B = (k.val+1) * B := by
  rw [sum_const_nat (m := B) (fun _ _ => rfl), Nat.card_Ico, ← Nat.add_mul]
  congr 1
  omega

/-- On each assigned row the matched coordinate is the unique
highest weighted term, including all columns outside the assignment. -/
theorem peak (hj : StrictMonoOn j S) (hi : i ∈ S) (hk : k ≠ i) :
    mass S j k * power (j i) k < mass S j i * power (j i) i := by
  simp only [mass, power, ← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  rcases lt_or_gt_of_ne hk with h | h
  · have hs := sum_lt_sum_of_nonempty
      (s := Ico k.val i.val) (f := slope S j) (g := fun _ => 2 * ((j i).val + 1))
      ⟨_, mem_Ico.mpr ⟨le_rfl, h⟩⟩ (fun _ hm => low_slope hj hi (mem_Ico.mp hm).2)
    have ht := step_sum k i h (2 * ((j i).val + 1))
    rw [height_diff h]
    omega
  · have hs := sum_lt_sum_of_nonempty
      (s := Ico i.val k.val) (g := slope S j) (f := fun _ => 2 * ((j i).val + 1))
      ⟨_, mem_Ico.mpr ⟨le_rfl, h⟩⟩ (fun _ hm => high_slope hi (j := j) (mem_Ico.mp hm).1)
    have ht := step_sum i k h (2 * ((j i).val + 1))
    rw [height_diff h]
    omega

end Erdos749.Trellis
