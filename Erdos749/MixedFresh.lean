import Erdos749.MixedPower

open Finset Real Erdos749.Packets Erdos749.Janson
open scoped Classical
noncomputable section
namespace Erdos749.Mixed

/-!
Frozen-prefix extensions. The old stage is retained exactly and
the mixed cost counts *only genuinely new summands*. The old self cap
does not increase. Conversely, for a hostile old stage even allowing
polynomially many self representations in the extension cannot avoid
the lower bound.
-/

variable {P k K u L H C : ℕ} {D G : Finset ℕ}

def gap (K : ℕ) := 4*(2*volume K+1)

def continuation (D : Finset ℕ) (P L K C H : ℕ) :=
  ∃ G, stage ((L*P)^2) K C G ∧ G ∩ range (P^2) = D ∧
    ∀ n, ways D (G \ D) n ≤ H

def forced (D : Finset ℕ) (P L K C k : ℕ) :=
  ∀ G, stage ((L*P)^2) K C G → ∃ n, k ≤ ways D (G \ D) n

lemma gap_big (hg : gap K ≤ L) : 2*K ≤ L := by
  unfold gap volume at hg
  nlinarith

lemma fresh_size (hr : ready K k) (hk : 256 ≤ k) (hg : gap K ≤ L)
    (hd : D.card ≤ (2*volume K+1)*P) (he : stage ((L*P)^2) K C G) :
    (L*P)/k^10 ≤ (G \ D).card := by
  have hh : G ⊆ D ∪ (G \ D) := by
    intro x hx
    by_cases h : x ∈ D
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  have hc := (card_le_card hh).trans (card_union_le _ _)
  have hl := he.card_large hr.1
  have ht := Nat.mul_le_mul_right P hg
  unfold gap at ht
  have hb : 4 ≤ k^10 := (by omega : 4 ≤ k).trans (Nat.le_self_pow (by decide) k)
  have hv := (Nat.mul_le_mul_right ((L*P)/k^10) hb).trans (Nat.mul_div_le (L*P) _)
  linarith only [hv,hc,hl,ht,hd]

/-- The extension is not required to contain D in this lower bound. -/
theorem hostile_prefix (h : calibrated P u k) (hr : ready K k) :
    ∃ D, stage (P^2) K (allowance K*k) D ∧ D.card ≤ (2*volume K+1)*P ∧
      ∀ L, gap K ≤ L → L ≤ 4*u^2 → forced D P L K ((k*u)^(2*k)) k := by
  obtain ⟨D,hd,hc,hh⟩ := hard_stage h hr
  refine ⟨D,hd,hc,?_⟩
  intro L hg hv G he
  have hL : 0 < L := by unfold gap at hg; omega
  apply hh L hL hv _ (sdiff_subset.trans he.1) (fresh_size hr h.hk hg hc he)
  exact fun n => (ways_mono sdiff_subset sdiff_subset n).trans (he.2.2 n)

/-- Conversely every old stage has a near-full extension with the
same representation cap. For the upper bound L ≥ 2K is sufficient. -/
theorem extend (hr : ready K k) (hk : 256 ≤ k) (hu : 0 < u)
    (hp : 4*K ≤ P) (hp' : P ≤ (k*u)^(64*k)) (hv : u^2 ≤ L) (hw : L ≤ 4*u^2)
    (hg : 2*K ≤ L) (hd : stage (P^2) K (allowance K*k) D) :
    continuation D P L K (allowance K*k) (4096*volume K*k) := by
  obtain ⟨F,hF,ha,hm⟩ := placed_response hr hk hu hp hp' hv hw hd.card_cost
  have hK := hr.1
  have hL : 0 < L := by omega
  have hs (a) (hx : a ∈ F) : 2*P^2 ≤ a := by
    apply Nat.le_of_mul_le_mul_left _ (volume_pos hr)
    calc
      _ = 2*(2*K*P)^2 := by unfold volume; ring
      _ ≤ 2*(L*P)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ hg) _)
      _ ≤ _ := ha _ hx
  have hi : P ≤ L*P := Nat.le_mul_of_pos_left _ hL
  have hu' : D ∪ F ⊆ range ((L*P)^2) :=
    union_subset (hd.1.trans (range_mono (Nat.pow_le_pow_left hi _))) hF.1
  have hb : 64*(1024*k)*volume K + 2*(4096*volume K*k) ≤ allowance K*k := by
    linarith only [allowance_bound hr,Nat.zero_le k]
  refine ⟨D ∪ F,⟨hu',?_,ways_separated hb hd.1 hs hd.2.2 hF.2.2 hm⟩,?_,?_⟩
  · exact (Nat.mul_le_mul_left _ (holes_mono subset_union_right _)).trans hF.2.1
  · ext a
    constructor
    · intro ha'
      obtain ⟨h₁,h₂⟩ := mem_inter.mp ha'
      rcases mem_union.mp h₁ with ha | ha
      · exact ha
      · have := hs _ ha
        have := mem_range.mp h₂
        omega
    · exact fun ha => mem_inter.mpr ⟨mem_union_left _ ha,hd.1 ha⟩
  · have hf : (D ∪ F) \ D ⊆ F := by
      intro a ha'
      obtain ⟨h₁,h₂⟩ := mem_sdiff.mp ha'
      exact (mem_union.mp h₁).resolve_left h₂
    exact fun n => (ways_mono Subset.rfl hf n).trans (hm n)

end Erdos749.Mixed
