import Erdos749.MosaicAllowance

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-! Group the exceptional columns by the old and fresh parts
of one selected reflection, then sum over the remaining vertices. -/

open Quint
variable {X Y S T A B : V} {n i j m R : ℕ} {a : Coin} {δ ε : ℝ} {D : Finset V}

structure Due (X Y : V) : Prop where
  clean : Disjoint X Y
  small : Y.card ≤ 5
  large : 9 ≤ (X ∪ Y).card
  covered : cover (X ∪ Y)

def rateCard (ε : ℝ) (A B : V) := if Main A B then 1110*ε else 202

lemma frame_cost (h : Control a δ ε) (hx : X.card ≤ 5)
    (hd : ∀ F ∈ D, Due X F ∧ Frame X F A B) :
    ∑ F ∈ D, wt a F ≤ rateCard ε A B * wt a B := by
  rcases D.eq_empty_or_nonempty with e|⟨F₀,h₀⟩
  · rw [e,sum_empty]
    refine mul_nonneg ?_ (wt_pos a B)
    unfold rateCard
    have := h.positive
    split <;> positivity
  have hh : (X ∪ B).card ≤ 10 := (card_union_le _ _).trans (Nat.add_le_add hx
    ((card_le_card (hd _ h₀).2.fresh).trans (hd _ h₀).1.small))
  let u := fun F => F \ B
  have hu (F) (hF : F ∈ D) : u F ∪ B = F := sdiff_union_of_subset (hd F hF).2.fresh
  have hi : Set.InjOn u ↑D := by
    intro F hF G hG he
    exact (hu F hF).symm.trans ((congrArg (· ∪ B) he).trans (hu G hG))
  have hg (U) (hU : U ∈ D.image u) :
      cover (X ∪ B ∪ U) ∧ U.card ≤ 2 ∧ (Main A B → U.card = 1) := by
    obtain ⟨F,hF,rfl⟩ := mem_image.mp hU
    obtain ⟨hf,hr⟩ := hd F hF
    refine ⟨?_,(hr.remainder hf.clean hx hf.small).1,fun he => ?_⟩
    · rw [union_assoc,union_comm B (u F),hu F hF]; exact hf.covered
    have hc := card_lt_card (show B ⊂ F from
      ⟨hr.fresh,fun g => hr.extra he (Subset.antisymm hr.fresh g)⟩)
    obtain ⟨_,_,hb⟩ := he
    have := hb.2
    have := hf.small
    unfold u
    rw [card_sdiff_of_subset hr.fresh]
    omega
  have he : ∑ U ∈ D.image u, wt a U ≤ rateCard ε A B := by
    unfold rateCard
    split
    next ht => exact one_allow h hh fun _ hf => ⟨(hg _ hf).1,(hg _ hf).2.2 ht⟩
    · exact extra_allow h hh fun _ hf => ⟨(hg _ hf).1,(hg _ hf).2.1⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right he (wt_pos a B))
  rw [sum_image hi,Finset.sum_mul]
  exact (sum_congr rfl fun F hF => (prod_sdiff (f := a.p) (hd F hF).2.fresh).symm).le

lemma sheet_cost (h : Control a δ ε) (ha : A.card ≤ 5) (hw : wt a A ≠ 0)
    (hd : ∀ B ∈ D, Main A B ∨ Rest A B) :
    ∑ B ∈ D, rateCard ε A B * wt a B ≤ 84000*ε := by
  rw [← sum_filter_add_sum_filter_not D (Main A)]
  have he (B) (hb : B ∈ D.filter (Main A)) : rateCard ε A B = 1110*ε :=
    ite_eq_left (mem_filter.mp hb).2
  have hf (B) (hb : B ∈ D.filter fun F => ¬Main A F) : rateCard ε A B = 202 :=
    ite_eq_right (mem_filter.mp hb).2
  rw [sum_congr rfl (fun B hb => congrArg (· * wt a B) (he B hb)),
    sum_congr (s₁ := D.filter (fun F => ¬Main A F)) rfl (fun B hb => congrArg (· * wt a B) (hf B hb)),
    ← Finset.mul_sum,← Finset.mul_sum]
  have hu := Quint.main_bound (X := A) (B := D.filter (Main A)) h
    (fun _ hb => (mem_filter.mp hb).2)
  have hv := residual (B := D.filter fun F => ¬Main A F) h ha hw
    (fun _ hb => (hd _ (mem_filter.mp hb).1).resolve_left (mem_filter.mp hb).2)
  have hh := h.positive
  exact (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
    (mul_le_mul_of_nonneg_left hv (by norm_num))).trans (by nlinarith [h.pos])

end Erdos749.Moment.Mosaic
