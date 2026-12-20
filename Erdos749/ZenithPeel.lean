import Erdos749.ZenithReveal
import Erdos749.ZenithCapacity

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Zenith

open Mosaic Quint Localize Sextet
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


def Series (a : Coin) (P : V) (N k : ℕ) (C : Finset V) :=
  ∀ D ∈ C, Sweep a P D N ∧ D.card ≤ k

def Loose (P : V) (N : ℕ) (C : Finset V) :=
  ∀ D ∈ C, Visible P D ∧ D ⊆ range N ∧ D.card ≤ 6

lemma peel {W : V → V → Prop} (h : ∀ D ∈ C, ∃ X ∈ E, X ⊆ D ∧ W X (D \ X))
    (ih : ∀ X ∈ E, ∀ G ⊆ C, (∀ D ∈ G, X ⊆ D ∧ W X (D \ X)) →
      weightSum a (G.image (· \ X)) ≤ κ) :
    weightSum a C ≤ weightSum a E * κ := by
  let f (X : V) := C.filter fun D => X ⊆ D ∧ W X (D \ X)
  apply Sextet.attach (F := f) (E := id)
  · intro D hd
    obtain ⟨X,hx,he⟩ := h _ hd
    exact ⟨X,hx,mem_filter.mpr ⟨hd,he⟩⟩
  · exact fun _ _ _ hd => (mem_filter.mp hd).2.1
  exact fun X hx => ih X hx (f X) (filter_subset _ _) (fun _ hd => (mem_filter.mp hd).2)

lemma shave (h : ∀ D ∈ C, Draw E D)
    (ih : ∀ X ∈ E, ∀ G ⊆ C, (∀ D ∈ G, X ⊆ D) →
      weightSum a (G.image (· \ X)) ≤ κ) :
    weightSum a C ≤ weightSum a E * κ := by
  apply peel (W := fun _ _ => True)
  · intro D hd
    obtain ⟨X,hx,he⟩ := h _ hd
    exact ⟨X,hx,he,trivial⟩
  exact fun X hx G hg he => ih X hx G hg (fun _ hd => (he _ hd).1)

lemma Series.subset (h : Series a P N k C) (hg : G ⊆ C) :
    Series a P N k G := fun _ hd => h _ (hg hd)

lemma Series.next (h : Series a P N (k+1) C) (hx : X.Nonempty)
    (he : ∀ D ∈ C, X ⊆ D) : Series a (P ∪ X) N k (C.image (· \ X)) := by
  intro Z hz
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hz
  obtain ⟨hs,hk⟩ := h _ hd
  refine ⟨sweep_next hs X,?_⟩
  rw [card_sdiff_of_subset (he D hd)]
  have := card_pos.mpr hx;omega

lemma Loose.next (h : Loose P N C) (a : Coin) (hg : G ⊆ C) (hx : X.Nonempty)
    (he : ∀ D ∈ G, X ⊆ D) : Series a (P ∪ X) N 5 (G.image (· \ X)) := by
  intro Z hz
  obtain ⟨D,hd,rfl⟩ := mem_image.mp hz
  obtain ⟨hv,hs,hk⟩ := h _ (hg hd)
  have hc : (D \ X).card ≤ 5 := by
    rw [card_sdiff_of_subset (he D hd)]
    have := card_pos.mpr hx;omega
  exact ⟨visible_sweep a (visible_next hv X) (mild_of_short hc) (sdiff_subset.trans hs),hc⟩

lemma empty_le (a : Coin) (h : ∀ D ∈ C, D = ∅) : weightSum a C ≤ 1 := by
  have hh : C ⊆ {∅} := fun _ hd => mem_singleton.mpr (h _ hd)
  apply (sum_le_sum_of_subset_of_nonneg hh (f := wt a) (fun _ _ _ => wt_pos a _)).trans
  simp [wt]

lemma nonempty_part (a : Coin) (C : Finset V) :
    weightSum a C ≤ 1 + weightSum a (C.filter Finset.Nonempty) := by
  let E := C.filter fun D => D = ∅
  apply le_trans _ (add_le_add_left (empty_le (C := E) a (fun _ hd => (mem_filter.mp hd).2)) _)
  apply split_le
  intro D hd
  exact (D.eq_empty_or_nonempty).imp (fun he => mem_filter.mpr ⟨hd,he⟩)
    (fun he => mem_filter.mpr ⟨hd,he⟩)

theorem Capacity.series (h : Capacity a N σ ρ K Ω) (hp : P.card + 3*k ≤ 32)
    (hc : Series a P N k C) : weightSum a C ≤ K^k := by
  induction k generalizing P C with
  | zero =>
    rw [pow_zero]
    exact empty_le a fun _ hd => card_eq_zero.mp (Nat.eq_zero_of_le_zero (hc _ hd).2)
  | succ k ih =>
    have hk := h.kp
    apply (nonempty_part a C).trans
    have hh : weightSum a (C.filter Finset.Nonempty) ≤ K/2 * K^k := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (h.deck (by omega : P.card ≤ 30)) (by positivity))
      apply shave
      · intro D hd
        exact first_draw (hc _ (mem_filter.mp hd).1).1 (mem_filter.mp hd).2
      intro X hx G hg he
      obtain ⟨h1,h2⟩ := deck_size hx
      exact ih (P := P ∪ X) (by have := card_union_le P X;omega)
        ((hc.subset (hg.trans (filter_subset _ _))).next h1 he)
    rw [pow_succ]
    linarith only [hh,one_le_pow₀ (by linarith [h.large] : 1 ≤ K) (n := k),
      mul_le_mul_of_nonneg_left h.large (pow_nonneg hk.le k)]

end Erdos749.Moment.Zenith
