import Erdos749.CrownCost

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


lemma Hook.entry (h : Hook I Y) (a : Coin) (hr : 12 ≤ R) (hi : I ⊆ S) (hy : Y ⊆ S) :
    matrix a R S I Y = -(wt a I * wt a Y)/2 := by
  obtain ⟨_,hs,_⟩ := h.axis
  have he := h.eight
  have hb : Balanced (I ∪ Y) := Quint.balanced_iff.mpr ⟨he,_,hs⟩
  have hg : shared I Y = ∅ := disjoint_iff_inter_eq_empty.mp h.dis
  have hu : I ∪ Y ≠ ∅ := by intro hf;rw [hf,card_empty] at he;omega
  rw [row a hi hy (by omega),hg,powerset_empty,sum_singleton,sdiff_empty,signed_small he.le,
    Quint.coeff,ite_eq_right hu,zero_add,bump_eight he,Quint.eight,ite_eq_left hb]
  have hw : wt a (I ∪ Y) = wt a I * wt a Y := prod_union h.dis
  rw [hw,show bargain a ∅ ∅ = 1 by simp [bargain,blank,taper]]
  ring

lemma Hook.separate (h : Hook I Y) : label Y ≠ label I := by
  intro he
  obtain ⟨h1,h2⟩ := Prod.mk.inj he
  rw [h1] at h2
  have hu : extra (which I) Y = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    exact disjoint_left.mp h.dis (extra_sub _ _ (by rwa [← h2])) (extra_sub _ _ hi)
  have hs := (is_pure.mp (h2.symm.trans hu)).1
  obtain ⟨n,hs',hn⟩ := h.axis
  have hn' : I.Nonempty := card_pos.mp (by rw [h.two]; decide)
  have hx := (hs.union (is_pure.mp hu).1).unique hs' (hn'.mono subset_union_left)
  obtain ⟨i,hi⟩ := hn'
  obtain ⟨hh,hj⟩ := hs _ hi
  exact hn (sum_known hi hj (by omega))

def half (a : Coin) (X Y : V) := if Hook X Y then wt a X * wt a Y / 2 else 0

lemma entry_eq (a : Coin) (hr : 12 ≤ R) (hx : X ⊆ S) (hy : Y ⊆ S) :
    cold a R S X Y = matrix a R S X Y + (half a X Y + half a Y X) := by
  by_cases hh : Hook X Y
  · have hg : ¬Hook Y X := by intro hg;have := hg.two;have := hh.six;omega
    rw [cold,ite_eq_left (Or.inl hh),half,half,ite_eq_left hh,ite_eq_right hg,hh.entry a hr hx hy]
    ring
  by_cases hg : Hook Y X
  · rw [cold,ite_eq_left (Or.inr hg),half,half,ite_eq_right hh,ite_eq_left hg,
      symmetric a R S X Y,hg.entry a hr hy hx]
    ring
  simp [cold,half,hh,hg]

lemma crossing (hr : 12 ≤ R) (hs : range N ⊆ S) (hx : X ∈ six N) (hy : Y ∈ six N)
    (b : M) (a : Coin) :
    (if label Y = label X then b X*b Y*matrix a R S X Y else 0) ≤
      b X*b Y*cold a R S X Y +
      (|b X*b Y| * penalty a R S X Y + |b Y*b X| * penalty a R S Y X) := by
  by_cases hh : Hook X Y
  · simp [hh.separate,cold,penalty,hh]
  by_cases hg : Hook Y X
  · simp [hg.separate.symm,cold,penalty,hg]
  simpa only [cold,penalty,hh,hg,or_self,ite_false] using same_or_burn hr hs hx hy b a

def wideNorm (a : Coin) (N R : ℕ) (S : V) (b : M) :=
  ∑ X ∈ six N, ∑ Y ∈ six N, b X*b Y*cold a R S X Y

lemma comparison (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (ht : 0 < τ) (hm : ρ ≤ τ^2) (b : M) :
    (∑ u ∈ (six N).image label, Mosaic.E a R S (poly a (group N u) b ^ 2)) ≤
      wideNorm a N R S b + 6*τ*K^7*norm2 a (six N) b := by
  simp_rw [sq,gram_eq]
  rw [class_sum (fun X Y => b X*b Y*matrix a R S X Y)]
  apply le_trans (sum_le_sum fun X hx => sum_le_sum fun Y hy =>
    crossing hr hs hx hy b a)
  simp only [sum_add_distrib]
  unfold wideNorm
  apply add_le_add_right
  conv_lhs => rhs; rw [sum_comm]
  linarith only [expense h hr hs ht hm b]

end Erdos749.Moment.Crown
