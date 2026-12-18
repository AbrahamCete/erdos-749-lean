import Erdos749.Pressure

open Finset MeasureTheory Real Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Angular

/-!
Trim to [K,N/2). A positive change in the reward from the discarded
pairs can occur only in the top half or on an old-old or old-new sum.
The bound counts possible targets rather than all representations.
-/

def core (A : Set ℕ) (K N : ℕ) := {a | a ∈ A ∧ K ≤ a ∧ a < N/2}

def toll (S T : Finset ℕ) (f : ℕ → ℝ) (s : ℕ) :=
  ∑ a ∈ S, ∑ b ∈ T, if a + b = s then f b else 0

def miss (A : Set ℕ) (K N s : ℕ) :=
  2 / pt N + toll (box A K) (box A K) (fun _ => 1 / pt K) s +
    toll (box A K) (box (core A K N) (N/2)) (fun b => 1 / pt b) s

variable {A : Set ℕ} {S T : Finset ℕ} {K N s a b : ℕ} {f : ℕ → ℝ}

lemma toll_nn (S T : Finset ℕ) (hf : ∀ i, 0 ≤ f i) (s : ℕ) : 0 ≤ toll S T f s :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg (hf _) le_rfl

lemma toll_pay (ha : a ∈ S) (hb : b ∈ T) (he : a + b = s) (hf : ∀ i, 0 ≤ f i) :
    f b ≤ toll S T f s := by
  have hh (i j : ℕ) : 0 ≤ if i + j = s then f j else 0 :=
    ite_nonneg (hf _) le_rfl
  have hu := single_le_sum (s := T) (fun j _ => hh a j) hb
  rw [ite_eq_left he] at hu
  exact hu.trans (single_le_sum (fun i _ => sum_nonneg fun j _ => hh i j) ha)

lemma toll_sum (S T : Finset ℕ) (hf : ∀ i, 0 ≤ f i) (N : ℕ) :
    ∑ s ∈ range N, toll S T f s ≤ S.card * ∑ b ∈ T, f b := by
  unfold toll
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  rw [sum_ite_eq]
  split
  · exact le_rfl
  · exact hf b

lemma miss_nn (A : Set ℕ) (K N s : ℕ) : 0 ≤ miss A K N s :=
  add_nonneg (add_nonneg (div_nonneg (by norm_num) (pt_pos _).le)
    (toll_nn _ _ (fun _ => (one_div_pos.mpr (pt_pos _)).le) _))
    (toll_nn _ _ (fun _ => (one_div_pos.mpr (pt_pos _)).le) _)

lemma sub_core (A : Set ℕ) (K N s : ℕ) :
    fibers (core A K N) s ⊆ fibers A s := by
  intro p hp
  obtain ⟨h,h₁,h₂⟩ := mem_fibers.mp hp
  exact mem_fibers.mpr ⟨h,h₁.1,h₂.1⟩

lemma old_pair (hs : s < N/2) (hd : sumRep A s ≠ sumRep (core A K N) s) :
    ∃ a ∈ box A K, ∃ b ∈ A, a+b=s := by
  by_contra! h
  have hr {u v : ℕ} (hu : u ∈ A) (hv : v ∈ A) (he : u+v=s) : u ∈ core A K N := by
    refine ⟨hu,?_,by omega⟩
    exact not_lt.mp fun ht => h u (mem_box.mpr ⟨ht,hu⟩) v hv he
  apply hd
  rw [sumRep_eq,sumRep_eq]
  refine congrArg Finset.card (Subset.antisymm ?_ (sub_core _ _ _ _))
  intro p hp
  obtain ⟨he,h₁,h₂⟩ := mem_fibers.mp hp
  exact mem_fibers.mpr ⟨he,hr h₁ h₂ he,hr h₂ h₁ (by omega)⟩

lemma miss_pay (hk : K ≤ s) (hd : sumRep A s ≠ sumRep (core A K N) s) :
    1 / den s ≤ miss A K N s := by
  have ht := toll_nn (box A K) (box A K)
    (f := fun _ => 1 / pt K) (fun _ => (one_div_pos.mpr (pt_pos K)).le) s
  have hb := toll_nn (box A K) (box (core A K N) (N/2))
    (f := fun i => 1 / pt i) (fun _ => (one_div_pos.mpr (pt_pos _)).le) s
  have hn : 0 ≤ 2 / pt N := div_nonneg (by norm_num) (pt_pos _).le
  unfold miss
  by_cases hs : s < N/2
  · obtain ⟨a,ha,b,h,he⟩ := old_pair hs hd
    by_cases h' : b < K
    · have hp := toll_pay (f := fun _ => 1 / pt K) ha (mem_box.mpr ⟨h',h⟩) he
        (fun _ => (one_div_pos.mpr (pt_pos K)).le)
      have hd' : pt K ≤ den s := by
        unfold pt den
        linarith only [show (K:ℝ) ≤ s by exact_mod_cast hk]
      exact (one_div_le_one_div_of_le (pt_pos K) hd').trans
        ((hp.trans (le_add_of_nonneg_left hn)).trans (le_add_of_nonneg_right hb))
    · have hv : b ∈ box (core A K N) (N/2) :=
        mem_box.mpr ⟨by omega,h,by omega,by omega⟩
      have hp := toll_pay (f := fun i => 1 / pt i) ha hv he
        (fun _ => (one_div_pos.mpr (pt_pos _)).le)
      have hd' : pt b ≤ den s := by
        unfold pt den
        linarith only [show (b:ℝ) ≤ s by exact_mod_cast (show b ≤ s by omega)]
      exact (one_div_le_one_div_of_le (pt_pos b) hd').trans
        (hp.trans (le_add_of_nonneg_left (add_nonneg hn ht)))
  · refine le_trans ?_ ((le_add_of_nonneg_right ht).trans (le_add_of_nonneg_right hb))
    rw [div_le_div_iff₀ (den_pos s) (pt_pos N)]
    unfold den pt
    linarith only [show (N:ℝ) ≤ 2*s+1 by exact_mod_cast (show N ≤ 2*s+1 by omega)]

end Erdos749.Angular
