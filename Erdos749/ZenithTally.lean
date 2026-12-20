import Erdos749.ZenithPeel

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Zenith

open Mosaic Quint Localize Sextet
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


lemma Capacity.singled (h : Capacity a N σ ρ K Ω) (hp : P.card ≤ 17)
    (hc : Series a P N 5 C) (he : ∀ D ∈ C, Singled P D) :
    weightSum a C ≤ K/8*σ*K^4 := by
  have hk := h.kp
  apply le_trans _ (mul_le_mul_of_nonneg_right (h.single (by omega : P.card ≤ 30)) (by positivity))
  apply shave (fun D hd => draw_single (he D hd))
  intro X hx G hg hh
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  exact h.series (by have := card_union_le P {i};rw [card_singleton] at this;omega)
    ((hc.subset hg).next (singleton_nonempty i) hh)

lemma Capacity.twice (h : Capacity a N σ ρ K Ω) (hp : P.card ≤ 14)
    (hc : Loose P N C) (he : ∀ D ∈ C, Twice P D) :
    weightSum a C ≤ σ^2*K^6 := by
  have hk := h.kp
  have hs := h.pos
  have ht := h.single (by omega : P.card ≤ 30)
  apply le_trans _ (show weightSum a (forcedSet P)*(K/8*σ*K^4) ≤ σ^2*K^6 from
    (mul_le_mul_of_nonneg_right ht (by positivity)).trans (by linarith only [show 0 ≤ σ^2*K^6 by positivity]))
  apply peel (W := fun X => Singled (P ∪ X)) (fun D hd => twice_draw (he _ hd))
  intro X hx G hg hh
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  apply h.singled (by have := card_union_le P {i};rw [card_singleton] at this;omega)
    (hc.next a hg (singleton_nonempty i) (fun _ hd => (hh _ hd).1))
  intro Z hz
  obtain ⟨_,hd,rfl⟩ := mem_image.mp hz
  exact (hh _ hd).2

lemma Capacity.burn (h : Capacity a N σ ρ K Ω) (hp : P.card ≤ 14)
    (hc : Series a P N 6 C) (he : ∀ D ∈ C, Burn P D) : weightSum a C ≤ ρ*K^6 := by
  let C₁ := C.filter (Draw (Zenith.light a P N))
  let C₂ := C.filter fun D => ∃ X ∈ knownPairs P, X ⊆ D ∧ Singled (P ∪ X) (D \ X)
  have hk := h.kp
  have hs := h.pos
  have h₁ : weightSum a C₁ ≤ K/4*ρ*K^5 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (h.light (by omega : P.card ≤ 30)) (by positivity))
    apply shave (fun _ hd => (mem_filter.mp hd).2)
    intro X hx G hg hh
    obtain ⟨h1,h2⟩ := deck_size (show X ∈ Zenith.deck a P N from mem_union_left _ hx)
    exact h.series (by have := card_union_le P X;omega)
      ((hc.subset (hg.trans (filter_subset _ _))).next h1 hh)
  have h₂ : weightSum a C₂ ≤ K/4*(K/8*σ*K^4) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (h.known (by omega : P.card ≤ 30)) (by positivity))
    apply peel (W := fun X => Singled (P ∪ X)) (fun _ hd => (mem_filter.mp hd).2)
    intro X hx G hg hh
    obtain ⟨h1,h2⟩ := deck_size (show X ∈ Zenith.deck a P N from mem_union_right _ hx)
    apply h.singled (by have := card_union_le P X;omega)
      ((hc.subset (hg.trans (filter_subset _ _))).next h1 (fun _ hd => (hh _ hd).1))
    intro Z hz
    obtain ⟨_,hd,rfl⟩ := mem_image.mp hz
    exact (hh _ hd).2
  have ht : weightSum a C ≤ weightSum a C₁ + weightSum a C₂ := by
    apply split_le
    intro D hd
    exact (cheap_draw (hc _ hd).1 (he _ hd)).imp (fun he => mem_filter.mpr ⟨hd,he⟩)
      (fun he => mem_filter.mpr ⟨hd,he⟩)
  linarith only [h₁,h₂,ht,mul_le_mul_of_nonneg_right h.tiny (pow_nonneg hk.le 6),
    show 0 ≤ σ*K^6 by positivity]

lemma Capacity.wide (h : Capacity a N σ ρ K Ω) (hp : P.card ≤ 14) :
    weightSum a (wide P N) ≤ K*Ω/2 := by
  have hh : weightSum a ((choices P N).image pair) ≤ K*Ω/4 :=
    (sum_image_le_of_nonneg (fun _ _ => wt_pos a _)).trans (h.size.pairs (by omega))
  apply (split_le a fun _ hd => mem_union.mp hd).trans
  linarith only [hh,h.single (by omega : P.card ≤ 30),h.kp,
    mul_le_of_le_one_right h.kp.le (h.tiny.trans h.small),
    le_mul_of_one_le_right h.kp.le h.one]

lemma Capacity.loose (h : Capacity a N σ ρ K Ω) (hp : P.card ≤ 14)
    (hc : Loose P N C) : weightSum a C ≤ Ω*K^6 := by
  have hk := h.kp
  apply (nonempty_part a C).trans
  have hh : weightSum a (C.filter Finset.Nonempty) ≤ K*Ω/2*K^5 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (h.wide hp) (by positivity))
    apply shave
    · intro D hd
      obtain ⟨hv,he,hs⟩ := hc _ (mem_filter.mp hd).1
      exact wide_draw hv hs he (mem_filter.mp hd).2
    intro X hx G hg he
    obtain ⟨h1,h2⟩ := wide_size hx
    exact h.series (by have := card_union_le P X;omega)
      (hc.next a (hg.trans (filter_subset _ _)) h1 he)
  have hu : 2 ≤ Ω*K^6 := (show 2 ≤ K by linarith [h.large]).trans
    ((le_self_pow₀ (by linarith [h.large] : 1 ≤ K) (by decide : 6 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) h.one))
  linarith only [hh,hu]

end Erdos749.Moment.Zenith
