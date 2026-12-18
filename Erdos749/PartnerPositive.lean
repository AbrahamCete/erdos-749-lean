import Erdos749.PartnerCount

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Partner

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {W : Finset (Set ℕ)}
variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair}

/-! The mixed budget grows with the exponent in the short-pair
bound, not with its implicit constant or the host's self cap. -/

variable (h : data W g p c d)

lemma valid_finite (i : ℕ) : valid W (pieces h i) g (price g p) :=
  done.tovalid (show done W (pieces h i) g (price g p) (base (stretch W c d p) i)
    (mass g i) (size g (stretch W c d p) i) from (stage h i).property)

lemma self_total : ∀ n, sumRep (total (pieces h)) n ≤ 2*g := by
  refine total_cap (increasing h) ?_
  intro i n
  have hh := (valid_finite h i).own n
  unfold count at hh
  omega

lemma mix_total (hD : D ∈ W) : compatible D (total (pieces h)) (price g p) := by
  apply compatible.of_test
  intro T n hb hm
  obtain ⟨i,hi⟩ := catches (increasing h) hb
  refine le_trans ?_ ((valid_finite h i).mixed D hD n)
  exact card_le_card fun _ hx => mem_filter.mpr ⟨hi hx,hm _ hx⟩

lemma disjoint_total (hD : D ∈ W) : Disjoint D (total (pieces h)) := by
  refine Set.disjoint_left.mpr ?_
  rintro x hx ⟨i,hi⟩
  exact (valid_finite h i).separate D hD _ hi hx

/-- No mixed assumption whatsoever between *different* hosts. The number
of hosts affects the growth constants, not the representation budgets. -/
theorem family (hg : 0 < g) (hs : ∀ D ∈ W, sparse D c) (hd : ∀ D ∈ W, economy D p d) :
    ∃ B : Set ℕ, (∀ D ∈ W, Disjoint D B ∧ compatible D B (price g p)) ∧
      (∀ n, sumRep B n ≤ 2*g) ∧ strong B g ∧ thin B g := by
  let h : data W g p c d := ⟨hg,hd,hs⟩
  exact ⟨_,fun _ hD => ⟨disjoint_total h hD,mix_total h hD⟩,self_total h,
    ⟨_,count_growth h⟩,count_control h⟩

theorem family_linear (hg : 0 < g) (hd : ∀ D ∈ W, economy D 0 d) :
    ∃ B : Set ℕ, (∀ D ∈ W, Disjoint D B ∧ compatible D B (2*g+1)) ∧
      (∀ n, sumRep B n ≤ 2*g) ∧ strong B g ∧ thin B g := by
  simpa [price] using family hg (fun D hD => of_linear (hd D hD)) hd

theorem partner (hg : 0 < g) (hs : sparse D c) (hd : economy D p d) :
    ∃ B : Set ℕ, Disjoint D B ∧ (∀ n, sumRep B n ≤ 2*g) ∧
      compatible D B (2*g+(4*g+2)*p+1) ∧
      ∀ᶠ N in atTop, N^g ≤ constant g (factor c d p)*(box B N).card^(2*g+1) := by
  let h : data {D} g p c d := ⟨hg,by simpa,by simpa⟩
  have he : stretch {D} c d p = factor c d p := by simp [stretch]
  rw [← he]
  exact ⟨_,disjoint_total h (mem_singleton_self _),self_total h,
    mix_total h (mem_singleton_self _),count_growth h⟩

theorem polynomial (hg : 0 < g) (hc : ∀ n, sumRep D n ≤ c) (hd : economy D p d) :
    ∃ B : Set ℕ, Disjoint D B ∧ (∀ n, sumRep B n ≤ 2*g) ∧
      compatible D B (2*g+(4*g+2)*p+1) ∧ strong B g := by
  obtain ⟨B,h₁,h₂,h₃,h₄⟩ := partner hg (of_cap hc) hd
  exact ⟨B,h₁,h₂,h₃,_,h₄⟩

theorem linear (hg : 0 < g) (hd : economy D 0 d) :
    ∃ B : Set ℕ, Disjoint D B ∧ (∀ n, sumRep B n ≤ 2*g) ∧
      compatible D B (2*g+1) ∧ strong B g := by
  obtain ⟨B,h₁,h₂,h₃,h₄⟩ := partner hg (of_linear hd) hd
  exact ⟨B,h₁,h₂,by simpa using h₃,_,h₄⟩

theorem below_four (hg : 0 < g) (hd : ∀ n, sumRep D n ≤ 3) :
    ∃ B : Set ℕ, Disjoint D B ∧ (∀ n, sumRep B n ≤ 2*g) ∧
      compatible D B (2*g+1) ∧ strong B g :=
  linear hg (low hd)

end Erdos749.Trap.Partner
