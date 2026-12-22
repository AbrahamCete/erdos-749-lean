import Erdos749.FaultEraseLimit

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
variable {A : Set ℕ} {R : Lists}

lemma discarded (A B : Set ℕ) (N : ℕ) :
    (box ((A+A) \ (B+B)) N).card ≤ Grove.debit A B N := by
  rw [Grove.debit,← card_product]
  apply le_trans _ (card_image_le (f:=fun p : Pair => p.1+p.2))
  apply card_le_card
  intro t ht
  obtain ⟨hl,hh,hu⟩ := mem_box.mp ht
  obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp hh
  by_cases hb : x ∈ B
  · have h : y ∉ B := fun hy' => hu (Set.mem_add.mpr ⟨x,hb,y,hy',rfl⟩)
    exact mem_image.mpr ⟨(y,x),mem_product.mpr ⟨mem_box.mpr ⟨by omega,hy,h⟩,
      mem_box.mpr ⟨by omega,hx⟩⟩,add_comm _ _⟩
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mem_box.mpr ⟨by omega,hx,hb⟩,
    mem_box.mpr ⟨by omega,hy⟩⟩,rfl⟩

theorem vanished (hc : ∀ t, sumRep A t ≤ C) (hr : Allowed C R) :
    Tendsto (fun N => ((A+A) \ (remain A R + remain A R)).partialDensity Set.univ N)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [debit_real hc hr (show 0 < ε/2 by positivity),
    eventually_gt_atTop 0] with N hh hn
  rw [Real.dist_eq,sub_zero,partial_eq,abs_of_nonneg
    (div_nonneg (preCount_nn _ _) (by positivity))]
  apply lt_of_le_of_lt _ (half_lt_self he)
  rw [div_le_iff₀ (by positivity : 0 < (N:ℝ))]
  exact (Nat.cast_le.mpr (discarded A (remain A R) N)).trans hh

lemma cap_kept (hc : ∀ t, sumRep A t ≤ C) (R : Lists) :
    ∀ t, sumRep (remain A R) t ≤ C := by
  intro t
  apply le_trans _ (hc t)
  rw [sumRep_eq,sumRep_eq]
  apply card_le_card
  intro p hp
  obtain ⟨hm,hx,hy⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨hm,hx.1,hy.1⟩

/-- The same candidate can be pruned against every allowed list,
with the cap retained and no loss in the ordinary lower density. -/
theorem avoid_iff : erdos_749 ↔
    ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∀ R : Lists, Allowed C R →
      ∃ U : Set ℕ, Disjoint U (flagged R) ∧
        1-ε ≤ (U+U).lowerDensity ∧ ∀ t, sumRep U t ≤ C := by
  constructor
  · intro h ε he
    obtain ⟨A,hd,hb⟩ := h ε he
    obtain ⟨C,hC⟩ := FiniteTest.bounded_iff.mp hb
    refine ⟨C,fun R hr => ⟨remain A R,?_,?_,cap_kept hC R⟩⟩
    · exact Set.disjoint_left.mpr fun _ hx => hx.2
    rw [prune hC hr]; exact hd
  intro h ε he
  obtain ⟨C,hC⟩ := h ε he
  obtain ⟨U,_,hd,hu⟩ := hC (fun _ => ∅) (by simp [Allowed])
  exact ⟨U,hd,FiniteTest.bounded_iff.mpr ⟨C,hu⟩⟩

end Erdos749.Fault
