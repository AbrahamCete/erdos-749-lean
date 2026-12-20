import Erdos749.CascadeCompact

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! A loss-free interface for arbitrarily deep cascades. After each step
thin to the certified lower size, and count the discarded exponent
in the conditional moment allowance. -/

variable {p e b t c D m : ℕ} {R : Row p} {s : State} {X : Book}

lemma Stock.normalize (h : Stock s R X (e+3) b 3 t c) :
    ∃ Y, Stock s R Y e b 0 (t+3) c := by
  have hp (k) : ∃ T ⊆ X k, T.card = min (X k).card (2^(e*k)) :=
    exists_subset_card_eq (min_le_left _ _)
  choose Y hy hc using hp
  have hs (k) (hk : Period s k) : (Y k).card = 2^(e*k) := by
    rw [hc,min_eq_right]
    simpa only [Nat.add_sub_cancel] using h.size k hk
  have hi (k l) : pairs Y k l ⊆ pairs X k l := product_subset_product (hy k) (hy l)
  refine ⟨Y,fun k hk x hx => h.small k hk x (hy _ hx),
    fun k hk => (hs k hk).ge,fun k hk => (hs k hk).le,?_,?_,?_⟩
  · intro k hk x hx
    exact (freq_sub (hy k) (hy k)).trans (h.diag _ hk x (hi k k hx))
  · intro k l hkl x hx
    exact (freq_sub (hy k) (hy l)).trans (h.mixed k l hkl x (hi k l hx))
  · intro k l hkl v hv
    rw [show e+(t+3) = e+3+t by omega]
    apply le_trans _ (h.cost k l hkl v (hy l hv))
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (hy k) (fun _ _ _ => Nat.zero_le _))
    exact sum_le_sum fun u _ => weight_le (power_pos _ _ _)
      (freq_sub (x := (u,v)) (hy k) (hy l))

/-- Select rows simultaneously for any finite cascade depth. -/
theorem simultaneous [Fact p.Prime] (f : ℕ → Level) (a : Clock)
    (hp : 2^D ≤ p) (hf : ∀ i < m, (f i).H ≤ D) (ha : a.h ≤ D)
    (hm : m ≤ s.L) (hr : deadline p D ≤ s.L)
    (ht : ∀ k l, Mixed s k l → a.Active k l → a.BottomRate D k l) :
    ∃ R : Row p, (∀ i < m, Excellent s D (f i) R) ∧
      ∀ k l, Mixed s k l → a.Quiet k l R := by
  let F := fun k l (w : Draw p s.N) =>
    (∀ i ∈ range m, (f i).Uniform D k l (extend w)) ∧ a.Quiet k l (extend w)
  have h₀ : 1 ≤ s.L := by unfold deadline at hr; omega
  have hh : ∀ k ≥ s.L, k ≤ s.N → ∀ l ∈ Ico s.L k,
      Risk (space p s.N) (2^(2*k)) (F k l) := by
    intro k hk hN l h
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp h
    have hu : 2^k*(2*2^(2*k)) ≤ 2^(4*k) := by
      rw [mul_comm 2 (2^_),← pow_succ,← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply Risk.and _ ((a.budget hN hp ha h₂ (ht _ _ ⟨h₁,h₂,hN⟩)).shrink
      ((Nat.le_mul_of_pos_left _ (by positivity)).trans hu))
    apply Risk.all (F := fun i w => (f i).Uniform D k l (extend w)) (2^k) (by positivity)
    · rw [card_range]; exact (hm.trans hk).trans Nat.lt_two_pow_self.le
    · intro i hi
      exact ((f i).good hp (hf i (mem_range.mp hi)) hN h₂.le (hr.trans hk)).shrink hu
  obtain ⟨w,_,hw⟩ := lottery (F := F) (show (space p s.N).Nonempty from univ_nonempty) h₀ hh
  have h (k l) (hkl : Mixed s k l) :=
    hw k hkl.left.1 hkl.left.2 l (mem_Ico.mpr ⟨hkl.1,hkl.2.1⟩)
  exact ⟨extend w,fun i hi k l hkl => (h k l hkl).1 i (mem_range.mpr hi),
    fun k l hkl => (h k l hkl).2⟩

end Erdos749.Cascade
