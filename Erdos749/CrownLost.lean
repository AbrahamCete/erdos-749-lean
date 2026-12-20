import Erdos749.CrownLayer

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


def clear (X Y : V) := Disjoint X Y ∧ Mosaic.Safe (X ∪ Y)

lemma clear_flip (X Y : V) : clear X Y ↔ clear Y X := by
  rw [clear,clear,disjoint_comm,union_comm]

lemma blocked (a : Coin) (hx : X.card ≤ 6) (hy : Y ∈ six N)
    (hc : ¬clear X Y) : Draw (deck a X N) Y := by
  by_cases hd : Disjoint X Y
  · have hh : ¬ Mosaic.Safe (X ∪ Y) := fun h => hc ⟨hd,h⟩
    unfold Mosaic.Safe at hh
    push Not at hh
    obtain ⟨n,hn⟩ := hh
    let W := Quint.reps n (X ∪ Y)
    have hw : 8 < W.card := by rwa [show W.card = r (X ∪ Y) n from Quint.reps_card _ _]
    have hs : Witness X Y W n := ⟨reps_small _ _,reflected _ _,hw.le⟩
    have he : W \ X ⊆ Y := fun _ h =>
      (mem_union.mp (hs.inside (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2
    exact moves hs hx (small_iff.mp hy).1
      (Or.inr (by have := card_sdiff_add_card_inter W X;have := card_le_card he;
                  have := (small_iff.mp hy).2; omega))
  obtain ⟨i,hi,hj⟩ := not_disjoint_iff.mp hd
  exact ⟨_,mem_union_left _ (mem_union_left _ (holds_single (listed hi))),singleton_subset_iff.mpr hj⟩

lemma blocked_sum (h : Capacity a N σ ρ K Ω) (hx : X.card ≤ 6) (hi : I.card = 2)
    (hc : C ⊆ six N) (he : ∀ Y ∈ C, ¬clear X Y ∧ Hook I Y) :
    weightSum a C ≤ K^6 := by
  have ht : Loose I N C :=
    fun Y hy => ⟨(he Y hy).2.visible (subset_refl _),small_iff.mp (hc hy)⟩
  have hk := h.kp
  apply le_trans _ (show weightSum a (deck a X N)*K^5 ≤ K^6 from
    (mul_le_mul_of_nonneg_right (h.deck (by omega)) (by positivity)).trans
      (by linarith only [show 0 ≤ K^6 by positivity]))
  apply shave (fun Y hy => blocked a hx (hc hy) (he Y hy).1)
  intro A ha G hg hh
  obtain ⟨h1,h2⟩ := deck_size ha
  exact h.series (by have := card_union_le I A; omega) (ht.next a hg h1 hh)

lemma pair_wt (a : Coin) (hp : ∀ i, a.p i ≤ σ) (hi : I.card = 2) : wt a I ≤ σ^2 := by
  obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp hi
  rw [wt,prod_insert (by simpa using hij),prod_singleton,sq]
  exact mul_le_mul (hp _) (hp _) (a.pos _) ((a.pos i).trans (hp i))

def lost (a : Coin) (X Y : V) :=
  if clear X Y then 0 else wt a X * wt a Y * shadow a X Y

lemma lost_nn (a : Coin) (X Y : V) : 0 ≤ lost a X Y := by
  rw [lost]
  split
  · exact le_rfl
  exact mul_nonneg (mul_nonneg (wt_pos a X) (wt_pos a Y)) (shadow_nn a X Y)

lemma lost_sym (a : Coin) (X Y : V) : lost a X Y = lost a Y X := by
  have he := clear_flip X Y
  by_cases hh : clear X Y
  · rw [lost,lost,ite_eq_left hh,ite_eq_left (he.mp hh)]
  rw [lost,lost,ite_eq_right hh,ite_eq_right (mt he.mpr hh),shadow_sym,mul_comm (wt a X)]

lemma lost_row (h : Capacity a N σ ρ K Ω) (hx : X ∈ six N) :
    ∑ Y ∈ six N, lost a X Y ≤ 10^13*ρ*K^6*wt a X := by
  have ht := (small_iff.mp hx).2
  let f (I Y : V) := if ¬clear X Y ∧ link I X Y then wt a X * wt a I * wt a Y else 0
  have he (Y) : lost a X Y = ∑ I ∈ tags X, f I Y := by
    by_cases hc : clear X Y
    · simp [lost,f,hc]
    rw [lost,ite_eq_right hc,shadow,weightSum,common,sum_filter,mul_sum]
    apply sum_congr rfl
    intro I _
    by_cases hi : link I X Y <;> simp [f,hc,hi]
    ring
  simp_rw [he]
  rw [sum_comm]
  have hw (I) (hi : I ∈ tags X) :
      ∑ Y ∈ six N, f I Y ≤ wt a X*ρ*K^6 := by
    have hh := (mem_powersetCard.mp hi).2
    have h1 := pair_wt a h.point hh
    have h2 := h1.trans ((pow_le_of_le_one h.pos.le (h.tiny.trans h.small)
      (by decide : 2 ≠ 0)).trans h.tiny)
    unfold f
    rw [← sum_filter,← mul_sum]
    have hv := wt_pos a X
    have hr := h.rp
    refine mul_le_mul (mul_le_mul_of_nonneg_left h2 hv) ?_
      (sum_nonneg fun _ _ => wt_pos a _) (by positivity)
    apply blocked_sum h ht hh (filter_subset _ _)
    intro Y hy
    exact ⟨(mem_filter.mp hy).2.1,(mem_filter.mp hy).2.2.2⟩
  apply (sum_le_card_nsmul _ _ _ hw).trans
  rw [nsmul_eq_mul]
  have h1 : ((tags X).card : ℝ) ≤ 10^13 := by exact_mod_cast tags_count ht
  have := wt_pos a X
  have := h.rp
  refine (mul_le_mul_of_nonneg_right h1 (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Erdos749.Moment.Crown
