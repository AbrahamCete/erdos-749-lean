import Erdos749.ExposureLift

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

variable {n N t g d c : ℕ} {a : Coin} {v : Draw Bits}

lemma vertex_fall (hn : n < N) (hm : matchD d a (range N) v) (j : ℕ) (hj : 2*j ≤ d) :
    v.E (fun F => fall j (count n F)) = Cubic.moment a j n := by
  have he (F) : fall j (count n F) = (j.factorial:ℝ) *
      ∑ U ∈ powersetCard j (slots n), query (ends n U) F := by
    rw [count,Marked.fall_eq (S := hits n F) (filter_subset _ _ : hits n F ⊆ slots n)]
    congr 1
    exact sum_congr rfl fun U hU =>
      by simp only [Marked.test,query,ends_sub (mem_powersetCard.mp hU).1]
  simp_rw [he]
  rw [Draw.scale,Draw.sum_E,Marked.elem_eq,Marked.elem]
  congr 1
  refine sum_congr rfl fun U hU => ?_
  obtain ⟨hu,hc⟩ := mem_powersetCard.mp hU
  have hh : (ends n U).card ≤ d := (card_union_le _ _).trans
    ((Nat.add_le_add (le_refl _) card_image_le).trans (by omega))
  rw [hm _ (ends_range hn hu) hh,ends_prod hu]
  rfl

lemma scalar_odd (hn : n < N) (ho : n%2 = 1) (hv : v.On (Face (2*g+1) n N))
    (hm : matchD (2*t) a (range N) v) : Cubic.Matches a t g n := by
  refine ⟨Icc 1 g,fun i => v.E (fun F => if count n F = i then 1 else 0),?_,?_⟩
  · intro i hi
    exact ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2,v.pos _ (by intro; split <;> norm_num)⟩
  intro j hj
  rw [← vertex_fall hn hm j (Nat.mul_le_mul_left 2 hj)]
  simp_rw [← Draw.scale_r]
  rw [← Draw.sum_E]
  apply hv.congr
  intro F hF
  have hx := hF.2
  rw [ordered,Moment.diag] at hx
  simp only [ho,one_ne_zero,false_and,ite_false] at hx
  have hh : count n F ∈ Icc 1 g := mem_Icc.mpr (by omega)
  simp [ite_mul,hh]

lemma scalar_test (h : Possible (2*t) (2*g+1)) :
    ∃ (a : Coin) (n : ℕ), (∀ i ∈ slots n, a.prob n i ≤ 1/1000) ∧ Cubic.Matches a t g n := by
  obtain ⟨a,ha,hh⟩ := h
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((Cubic.small_late ha).and hh)
  obtain ⟨hc,hu⟩ := hB (2*B+1) (by omega)
  obtain ⟨v,hv,hm⟩ := hu _ (Nat.lt_succ_self _)
  exact ⟨a,_,hc,scalar_odd (Nat.lt_succ_self _) (by omega) hv hm⟩

theorem not_fifteen : ¬Possible 8 15 := by
  intro h
  obtain ⟨_,_,hl,hm⟩ := scalar_test (t := 4) (g := 7) h
  exact Cubic.exclude_seven hl hm

theorem not_seven : ¬Possible 4 7 := by
  intro h
  obtain ⟨_,_,hl,hm⟩ := scalar_test (t := 2) (g := 3) h
  exact Cubic.exclude_three hl hm

theorem not_nine : ¬Possible 6 9 := by
  rintro ⟨a,ha,hh⟩
  have he : ∀ᶠ n in atTop, ∃ N w, Marked.Vertices a n N w ∧ Marked.missed n N w ≤ 0 := by
    filter_upwards [hh] with n hn
    obtain ⟨v,hv,hm⟩ := hn _ (Nat.lt_succ_self _)
    obtain ⟨w,hw,hc,hu⟩ := weights hv hm
    refine ⟨n+1,w,⟨by omega,fun _ h => hw _ (mem_powerset.mpr h),?_,hu⟩,?_⟩
    · exact fun _ h h' => hc _ (mem_powerset.mpr h) fun he => (not_lt_of_ge he.2.2) h'
    · unfold Marked.missed
      refine sum_nonpos fun F hF => ?_
      split_ifs with h
      · exact (hc F hF (fun he => by have := he.2.1; omega)).le
      · exact le_rfl
  obtain ⟨c,hc,hu⟩ := Marked.degree_six (H := fun _ => 0) ha (fun _ => le_rfl) he
  obtain ⟨N,hN,hi⟩ := ((eventually_gt_atTop 1).and hu).exists
  have ht := log_pos (show (1:ℝ) < N by exact_mod_cast hN)
  simp only [sum_const_zero] at hi
  exact (not_lt_of_ge hi) (by positivity)

theorem low (hl : 6 ≤ d) (hu : d ≤ 7) : Possible d (2*g+1) ↔ 5 ≤ g := by
  refine ⟨fun h => ?_,fun hg => seven.relax hu (by omega)⟩
  by_contra ht
  exact not_nine (h.relax hl (by omega))

theorem high (hl : 8 ≤ d) (hu : d ≤ 11) : Possible d (2*g+1) ↔ 8 ≤ g := by
  refine ⟨fun h => ?_,fun hg => eleven.relax hu (by omega)⟩
  by_contra ht
  exact not_fifteen (h.relax hl (by omega))

end Erdos749.Moment.Exposure
