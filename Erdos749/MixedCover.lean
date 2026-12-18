import Erdos749.MixedFailure

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
Covering a prescribed list of different positions costs at most
(k/q)^length. The row witnessing membership can vary with the position.
-/

variable {M k s q b : ℕ} {F : Finset ℕ}

variable [NeZero q]

lemma mean_on (S : Finset (Space k M)) :
    (univ.expect fun w : Mask (Space k M) q => Janson.hit S w) = (q:ℝ)⁻¹ ^ S.card := by
  convert mean_hit (q := q) S using 1
  congr!

lemma history_row {w : Mask (Space k M) q} {d : Fin (2*M)} (h : d.val ∈ history w) :
    ∃ i, w (i,d) = 0 := by
  obtain ⟨j,hj,hje⟩ := mem_image.mp h
  obtain rfl := Fin.ext hje
  exact (mem_filter.mp hj).2

def occupied (hF : F ⊆ range (2*M)) (a : F → Fin k) :=
  univ.image (fun d => ((a d), (⟨d.val,mem_range.mp (hF d.property)⟩ : Fin (2*M))))

lemma occupied_card (hF : F ⊆ range (2*M)) (a : F → Fin k) :
    (occupied hF a).card = F.card := by
  rw [occupied,card_image_of_injective]
  · simp
  · intro d j h
    exact Subtype.ext (congrArg (fun z : Space k M => z.2.val) h)

lemma covers (hF : F ⊆ range (2*M)) (w : Mask (Space k M) q) :
    flag (F ⊆ history w) ≤ ∑ a : F → Fin k, Janson.hit (occupied hF a) w := by
  apply union_flag (fun a _ => hit_nn _ _)
  intro h
  have he (d : F) : ∃ i, w (i,⟨d.val,mem_range.mp (hF d.property)⟩) = 0 :=
    history_row (h d.property)
  choose a ha using he
  refine ⟨a,mem_univ _,?_⟩
  apply le_of_eq
  symm
  unfold Janson.hit
  apply ite_eq_left
  intro x hx
  obtain ⟨d,_,rfl⟩ := mem_image.mp hx
  exact ha d

lemma cover_mean (F : Finset ℕ) :
    (univ.expect fun w : Mask (Space k M) q => flag (F ⊆ history w)) ≤
      ((k:ℝ)/q)^F.card := by
  by_cases hF : F ⊆ range (2*M)
  · refine (expect_le_expect (s := univ) (fun w _ => covers (k := k) (q := q) hF w)).trans ?_
    rw [expect_sum_comm]
    simp [mean_on,occupied_card,div_eq_mul_inv,mul_pow]
  · have hh (w : Mask (Space k M) q) : flag (F ⊆ history w) = 0 :=
      flag_zero fun h => hF (h.trans (history_range w))
    simp only [hh,expect_const univ_nonempty]
    positivity

lemma history_size (w : Mask (Space k M) q) :
    ((history w).card : ℝ) = ∑ n ∈ range (2*M), flag ({n} ⊆ history w) := by
  have h : (range (2*M)).filter (fun n => n ∈ history w) = history w :=
    filter_mem_eq_inter.trans (inter_eq_right.mpr (history_range w))
  unfold flag
  simp only [singleton_subset_iff,← sum_filter,h,sum_const,nsmul_eq_mul,mul_one]

lemma history_mean :
    (univ.expect fun w : Mask (Space k M) q => ((history w).card : ℝ)) ≤
      2*M*k/(q:ℝ) := by
  simp_rw [history_size]
  rw [expect_sum_comm]
  refine (sum_le_sum (fun n _ => cover_mean (M := M) (k := k) (q := q) {n})).trans ?_
  simp
  exact le_of_eq (by ring)

end Erdos749.Mixed
