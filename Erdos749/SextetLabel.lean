import Erdos749.SextetAlternative

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

/-- First a pure reflection, then an arbitrary two-pair core. -/
def which (X : V) :=
  if h : ∃ n, Quint.Even n X ∧ X.Nonempty then h.choose
  else if h : ∃ n, 4 ≤ (spine n X).card then h.choose else 0

def label (X : V) := (which X, extra (which X) X)

lemma labels_small (hx : X ⊆ range N) : which X < 2*N+1 := by
  have he (m) (Z : V) (hz : Z ⊆ X) (hh : Sym m Z) (hn : Z.Nonempty) : m < 2*N+1 := by
    obtain ⟨i,hi⟩ := hn
    obtain ⟨h1,h2⟩ := hh _ hi
    have := mem_range.mp (hx (hz hi))
    have := mem_range.mp (hx (hz h2))
    omega
  unfold which
  split
  next h => exact he _ _ (subset_refl _) h.choose_spec.1.1 h.choose_spec.2
  next =>
    split
    next h => exact he h.choose _ (core_sub _ _) (core_even _ _).1 (card_pos.mp (by have := h.choose_spec; omega))
    next => omega

lemma prefer (he : Quint.Even n X) (hn : X.Nonempty) : which X = n := by
  have h : ∃ n, Quint.Even n X ∧ X.Nonempty := ⟨n,he,hn⟩
  rw [which,dite_eq_left h]
  exact h.choose_spec.1.1.unique he.1 hn

lemma prefer_big (hh : 4 ≤ (spine n X).card)
    (hu : ∀ m, 4 ≤ (spine m X).card → n = m) : which X = n := by
  unfold which
  split
  next h =>
    have hv := to_core h.choose_spec.1 (subset_refl _)
    exact (hu _ (hh.trans ((card_le_card (core_sub _ _)).trans (card_le_card hv)))).symm
  next =>
    have h : ∃ m, 4 ≤ (spine m X).card := ⟨n,hh⟩
    rw [dite_eq_left h]
    exact (hu _ h.choose_spec).symm

lemma Normal.picked (h : Normal X Y) (hs : Witness X Y S n)
    (ha : Quint.Even n (X \ Y)) (hb : Quint.Even n (Y \ X)) :
    which Y = n := by
  by_cases hu : extra n X = ∅
  · have hh : (S ∩ Y).Nonempty := card_pos.mp (by have := hs.swap.size h.left; omega)
    exact prefer (is_pure.mp ((common ha hb).symm.trans hu)) (hh.mono inter_subset_right)
  obtain ⟨hc,he,-⟩ := common_full hs h.left h.right ha hb hu
  exact prefer_big (n := n) (by rw [he, hc])
    (fun _ => unique_core (h.known hs) h.new hb hc h.right)

theorem Normal.same (h : Normal X Y) (h1 : Linked X Y) (h2 : Linked Y X) :
    label X = label Y := by
  by_cases he : X = Y
  · rw [he]
  have hw : ∃ S n, Witness X Y S n := by
    by_cases hx : Y ⊆ X
    · obtain ⟨i,hi,hi'⟩ := not_subset.mp (show ¬ X ⊆ Y from
        fun hh => he (Subset.antisymm hh hx))
      obtain ⟨S,n,_,hs⟩ := h2 _ (mem_sdiff.mpr ⟨hi,hi'⟩)
      exact ⟨S,n,hs.swap⟩
    obtain ⟨i,hi,hi'⟩ := not_subset.mp hx
    obtain ⟨S,n,_,hs⟩ := h1 _ (mem_sdiff.mpr ⟨hi,hi'⟩)
    exact ⟨S,n,hs⟩
  obtain ⟨S,n,hs⟩ := hw
  have ha := h.swap.pairs hs.swap h2
  have hb := h.pairs hs h1
  rw [label,label,h.picked hs ha hb,h.swap.picked hs.swap hb ha,common ha hb]

end Erdos749.Moment.Sextet
