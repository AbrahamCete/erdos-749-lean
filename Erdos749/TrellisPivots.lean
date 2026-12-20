import Erdos749.TrellisSlopes

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped Pointwise
open Submodule Module
variable {K Y : Type} [Field K] {d : ℕ} {S T : Finset (Fin d)}
variable {j : Fin d → Fin d} {i k a b : Fin d} {x y : Fin d → Y → K}

def left (x : Fin d → Y → K) (m : ℕ) : Submodule K (Y → K) :=
  1 ⊔ span K (x '' {i | m ≤ i.val})

def right (x y : Fin d → Y → K) (m : ℕ) : Submodule K (Y → K) :=
  left x 0 ⊔ span K (y '' {j | j.val < m})

def columns (x : Fin d → Y → K) : Finset (Fin d) :=
  univ.filter fun i => x i ∉ left x (i.val+1)

def rows (x y : Fin d → Y → K) : Finset (Fin d) :=
  univ.filter fun j => y j ∈ right x y j.val

lemma left_anti (x : Fin d → Y → K) : Antitone (left x) := by
  intro i j hij
  exact sup_le_sup_left (span_mono (Set.image_mono fun _ hk => hij.trans hk)) _

lemma right_mono (x y : Fin d → Y → K) : Monotone (right x y) := by
  intro i j hij
  exact sup_le_sup_left (span_mono (Set.image_mono fun _ hk => lt_of_lt_of_le hk hij)) _

lemma left_mem : x i ∈ left x i.val :=
  mem_sup_right (subset_span ⟨i, show i.val ≤ i.val from le_rfl, rfl⟩)

lemma right_mem : y i ∈ right x y (i.val+1) :=
  mem_sup_right (subset_span ⟨i, Nat.lt_succ_self _, rfl⟩)

lemma column_out (h : i ∉ columns x) : x i ∈ left x (i.val+1) := by
  simpa [columns] using h

lemma row_in (h : i ∈ rows x y) : y i ∈ right x y i.val := by
  simpa [rows] using h

lemma telescope (u : ℕ → ℕ) (d : ℕ) :
    (∑ i : Fin d, u (i.val + 1)) + u 0 = (∑ i : Fin d, u i.val) + u d := by
  rw [Fin.sum_univ_eq_sum_range (fun i => u (i+1)),
    Fin.sum_univ_eq_sum_range u]
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ, sum_range_succ]
    omega

variable [Fintype Y]

lemma columns_bound : (columns x).card + finrank K (left x d) ≤ finrank K (left x 0) := by
  let u := fun m => finrank K (left x m)
  have he (i : Fin d) : (if x i ∉ left x (i.val+1) then 1 else 0) + u (i.val+1) ≤ u i.val := by
    have hm := left_anti x (Nat.le_succ i.val)
    split_ifs with h
    · rw [zero_add]
      exact Submodule.finrank_mono hm
    · have hlt : left x (i.val+1) < left x i.val :=
        lt_of_le_not_ge hm (fun h' => h (h' left_mem))
      exact (Nat.add_comm _ _).trans_le (Submodule.finrank_lt_finrank_of_lt hlt)
  have hh := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_add_distrib] at hh
  rw [columns, card_filter]
  change _ + u d ≤ u 0
  have := telescope u d
  omega

lemma rows_bound : d + finrank K (left x 0) ≤ (rows x y).card + finrank K (right x y d) := by
  let u := fun m => finrank K (right x y m)
  have he (i : Fin d) : 1 + u i.val ≤
      (if y i ∈ right x y i.val then 1 else 0) + u (i.val+1) := by
    have hm := right_mono x y (Nat.le_succ i.val)
    split_ifs with h
    · exact Nat.add_le_add_left (Submodule.finrank_mono hm) _
    · have hlt : right x y i.val < right x y (i.val+1) :=
        lt_of_le_not_ge hm (fun h' => h (h' right_mem))
      rw [zero_add, Nat.add_comm]
      exact Submodule.finrank_lt_finrank_of_lt hlt
  have hh := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_add_distrib, sum_add_distrib, sum_const_nat (m := 1) (fun _ _ => rfl),
    card_univ, Fintype.card_fin, mul_one] at hh
  rw [rows, card_filter]
  have h0 : finrank K (left x 0) ≤ u 0 := Submodule.finrank_mono le_sup_left
  change _ ≤ _ + u d
  have := telescope u d
  omega

theorem pivots [Nonempty Y] (h : finrank K (right x y d) ≤ d+1) :
    ∃ j : Fin d → Fin d, StrictMonoOn j (columns x) ∧
      ∀ i ∈ columns x, y (j i) ∈ right x y (j i).val := by
  have hp : 0 < finrank K (left x d) := by
    have hm : (1 : Y → K) ∈ left x d := Submodule.one_le.mp le_sup_left
    let _ : Nontrivial (left x d) := ⟨0, ⟨1, hm⟩, fun h => zero_ne_one
      (congrArg (fun z : left x d => z.1) h)⟩
    exact Module.finrank_pos
  have hc : (columns x).card ≤ (rows x y).card := by
    have := columns_bound (x := x)
    have := rows_bound (x := x) (y := y)
    omega
  obtain ⟨j, hj, hj'⟩ := assignment hc
  exact ⟨j, hj, fun i hi => row_in (hj' i hi)⟩

end Erdos749.Trellis
