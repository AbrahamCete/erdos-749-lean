import Erdos749.CrownLost

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


/-!
Repartitioning two six-columns produces a different 6-by-6 matrix
entry on the same twelve vertices. Price the eight hidden vertices
(the six in the column plus both anchors) in two short stages. At
least one stage must pay for a singleton or for a third moment.
-/

def gates (P : V) (N : ℕ) :=
  (six N).filter (fun D => Visible P D ∧ D.card ≤ 5)

def cheap (a : Coin) (P : V) (N : ℕ) (D : V) := Burn P D ∨ Draw (Zenith.light a P N) D

def joint (a : Coin) (P : V) (N : ℕ) (D : V) :=
  ∃ A ∈ gates P N, A ⊆ D ∧ D \ A ∈ gates (P ∪ A) N ∧
    (cheap a P N A ∨ cheap a (P ∪ A) N (D \ A))

lemma gate_iff : D ∈ gates P N ↔ D ⊆ range N ∧ Visible P D ∧ D.card ≤ 5 := by
  rw [gates,mem_filter,Sextet.small_iff]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,by omega⟩,h.2⟩⟩

lemma gate_series (a : Coin) (hc : C ⊆ gates P N) : Series a P N 6 C := by
  intro D hd
  obtain ⟨he,hv,hh⟩ := gate_iff.mp (hc hd)
  exact ⟨visible_sweep a hv (mild_of_short hh) he,by omega⟩

lemma gates_bound (h : Capacity a N σ ρ K Ω) (hp : P.card ≤ 14)
    (hc : C ⊆ gates P N) : weightSum a C ≤ K^6 :=
  h.series (by omega) (gate_series a hc)

lemma cheap_bound (h : Capacity a N σ ρ K Ω) (hp : P.card ≤ 14)
    (hc : C ⊆ gates P N) (he : ∀ D ∈ C, cheap a P N D) :
    weightSum a C ≤ 2*ρ*K^6 := by
  let C₁ := C.filter (Burn P)
  let C₂ := C.filter (Draw (Zenith.light a P N))
  have hk := h.kp
  have hr := h.rp
  have hu := gate_series a hc
  have h₁ : weightSum a C₁ ≤ ρ*K^6 := h.burn hp (hu.subset (filter_subset _ _))
    (fun _ hd => (mem_filter.mp hd).2)
  have h₂ : weightSum a C₂ ≤ K/4*ρ*K^5 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (h.light (by omega : P.card ≤ 30)) (by positivity))
    apply shave (fun _ hd => (mem_filter.mp hd).2)
    intro X hx G hg hh
    obtain ⟨h1,h2⟩ := deck_size (show X ∈ Zenith.deck a P N from mem_union_left _ hx)
    exact h.series (by have := card_union_le P X;omega)
      ((hu.subset (hg.trans (filter_subset _ _))).next h1 hh)
  have ht : weightSum a C ≤ weightSum a C₁ + weightSum a C₂ :=
    split_le a fun _ hd => (he _ hd).imp (fun hf => mem_filter.mpr ⟨hd,hf⟩)
      (fun hf => mem_filter.mpr ⟨hd,hf⟩)
  linarith only [h₁,h₂,ht,show 0 ≤ ρ*K^6 by positivity]

lemma joint_range (h : Capacity a N σ ρ K Ω) (hp : P.card ≤ 9)
    (hc : ∀ D ∈ C, joint a P N D) : weightSum a C ≤ 4*ρ*K^12 := by
  let E := (gates P N).filter (cheap a P N)
  let C₁ := C.filter (fun D => ∃ A ∈ E, A ⊆ D ∧ D \ A ∈ gates (P ∪ A) N)
  let C₂ := C.filter (fun D => ∃ A ∈ gates P N, A ⊆ D ∧
    D \ A ∈ gates (P ∪ A) N ∧ cheap a (P ∪ A) N (D \ A))
  have hk := h.kp
  have hr := h.rp
  have h₁ : weightSum a C₁ ≤ 2*ρ*K^6 * K^6 := by
    have hu : weightSum a E ≤ 2*ρ*K^6 :=
      cheap_bound h (by omega : P.card ≤ 14) (filter_subset _ _) fun _ h => (mem_filter.mp h).2
    apply le_trans _ (mul_le_mul_of_nonneg_right hu (by positivity))
    apply peel (W := fun A D => D ∈ gates (P ∪ A) N) (fun _ hd => (mem_filter.mp hd).2)
    intro A ha G _ he
    have hv := (gate_iff.mp (mem_filter.mp ha).1).2.2
    apply gates_bound h (by have := card_union_le P A;omega : (P ∪ A).card ≤ 14)
    intro D hd
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hd
    exact (he _ hb).2
  have h₂ : weightSum a C₂ ≤ K^6 * (2*ρ*K^6) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (gates_bound h (by omega : P.card ≤ 14) (subset_refl _)) (by positivity))
    apply peel (W := fun A D => D ∈ gates (P ∪ A) N ∧ cheap a (P ∪ A) N D)
      (fun _ hd => (mem_filter.mp hd).2)
    intro A ha G _ he
    have hv := (gate_iff.mp ha).2.2
    apply cheap_bound h (by have := card_union_le P A;omega : (P ∪ A).card ≤ 14)
    · intro D hd
      obtain ⟨B,hb,rfl⟩ := mem_image.mp hd
      exact (he _ hb).2.1
    intro D hd
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hd
    exact (he _ hb).2.2
  have ht : weightSum a C ≤ weightSum a C₁ + weightSum a C₂ := by
    apply split_le
    intro D hd
    obtain ⟨A,ha,hs,hg,he|he⟩ := hc _ hd
    · exact Or.inl (mem_filter.mpr ⟨hd,A,mem_filter.mpr ⟨ha,he⟩,hs,hg⟩)
    exact Or.inr (mem_filter.mpr ⟨hd,A,ha,hs,hg,he⟩)
  linarith only [h₁,h₂,ht]

lemma joint_bound (h : Capacity a N σ ρ K Ω) (hp : P.card ≤ 6)
    (hc : ∀ D ∈ C, joint a P N D) : weightSum a C ≤ 4*ρ*K^12 :=
  joint_range h (hp.trans (by decide)) hc

end Erdos749.Moment.Crown
