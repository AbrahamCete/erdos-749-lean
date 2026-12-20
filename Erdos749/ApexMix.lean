import Erdos749.ApexWindow

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

/-! The short basis is sampled, not adjoined to an independent
draw. This keeps the *entire* common profile, including early bits.
No mixed-cap bound for adjoining a fixed basis is assumed. -/

variable {P : Form} {p : ℕ → ℝ}

def blend (P : Form) (J : V → Form) : Form where
  toFun f := P fun D => J D f
  map_add' f g := by
    change P (fun D => J D (f+g)) = _
    have he : (fun D => J D (f+g)) = (fun D => J D f) + (fun D => J D g) := by
      ext D
      simp
    rw [he,map_add]
  map_smul' c f := by
    change P (fun D => J D (c • f)) = _
    have he : (fun D => J D (c • f)) = c • fun D => J D f := by ext D; simp
    rw [he,map_smul]
    rfl

def tail (p : ℕ → ℝ) (n i : ℕ) := if i < n then 0 else p i

lemma conditional (hd : D ⊆ range n) (p : ℕ → ℝ) (X : V) :
    (∏ i ∈ X \ D, tail p n i) =
      (∏ i ∈ X \ range n, p i) * Marked.test (X ∩ range n) D := by
  by_cases hh : X ∩ range n ⊆ D
  · have he : X \ D = X \ range n := by
      apply Finset.ext
      intro i
      refine (Finset.mem_sdiff.trans (Iff.trans ?_ Finset.mem_sdiff.symm))
      have ht : i ∈ X → i ∈ range n → i ∈ D := fun h u => hh (mem_inter.mpr ⟨h,u⟩)
      grind
    rw [he]
    simp only [Marked.test,hh,ite_true,mul_one]
    exact prod_congr rfl fun i hi => by
      simp [tail,show ¬i<n from fun h => (mem_sdiff.mp hi).2 (mem_range.mpr h)]
  obtain ⟨i,hi,hx⟩ := not_subset.mp hh
  have he := mem_inter.mp hi
  rw [prod_eq_zero (mem_sdiff.mpr ⟨he.1,hx⟩) (by simp [tail,mem_range.mp he.2])]
  simp [Marked.test,hh]

lemma Window.conditional (h : Window C d n T p P) (hx : X.card ≤ d) :
    P (fun D => ∏ i ∈ X \ D, tail p n i) = ∏ i ∈ X, p i := by
  have he : P (fun D => ∏ i ∈ X \ D, tail p n i) =
      P ((∏ i ∈ X \ range n, p i) • Marked.test (X ∩ range n)) :=
    h.cong fun D hd => Apex.conditional hd.1 _ _
  rw [he,map_smul,h.read inter_subset_right ((card_le_card inter_subset_left).trans hx),smul_eq_mul]
  have hg := prod_sdiff (f := p) (show X \ range n ⊆ X from sdiff_subset)
  rwa [sdiff_sdiff_self_left,mul_comm] at hg

theorem mix (h : Window C d n T p P)
    (hu : ∀ F, Check C n T F → Ground F C d s z) :
    ∃ L, Oracle ∅ (C+4*d+18) d s p L := by
  have hh (D : V) : ∃ J : Form, Check C n T D →
      Oracle D (C+4*d+18) d s (tail p n) J := by
    by_cases hd : Check C n T D
    · obtain ⟨J,hJ⟩ := oracle (hu _ hd) (tail p n)
      exact ⟨J,fun _ => hJ⟩
    exact ⟨0,fun u => False.elim (hd u)⟩
  choose J hJ using hh
  refine ⟨blend P J,?_,?_⟩
  · intro f g he
    change P (fun D => J D f) = P (fun D => J D g)
    exact h.cong fun D hd => (hJ D hd).restrict fun F _ hf => he F (empty_subset _) hf
  intro U X ht hx
  change P (fun D => J D (vacant U X)) = _
  rw [h.cong (fun D hd => (hJ D hd).eval ht hx)]
  by_cases he : U = ∅
  · simpa [he] using h.conditional hx
  simp [he]
  exact map_zero P

end Erdos749.Moment.Apex
