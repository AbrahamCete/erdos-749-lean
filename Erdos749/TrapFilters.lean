import Erdos749.TrapGeneric

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

open Packets.Clusters

variable {h K : ℕ} {f φ : ℕ → ℕ}

lemma freeze_eq (hf : F ⊆ range N) (hg : F ⊆ G) (hh : ∀ x ∈ G, x < N → x ∈ F) :
    G ∩ range N = F :=
  Subset.antisymm (fun _ hx => hh _ (mem_inter.mp hx).1 (mem_range.mp (mem_inter.mp hx).2))
    (subset_inter hg hf)

lemma generic_push (hc : 4 ≤ c) :
    ∀ᶠ x in _root_.residual (Space c), ∃ᶠ L in atTop, push (sequence x) L := by
  let P (j : ℕ) (F : Finset ℕ) := ∃ L ≥ j, push F L
  have hp (j : ℕ) : extendible c (P j) := by
    intro N F hf h
    let L := j+N+1
    have hu : N ≤ 2^L := le_trans (by unfold L; omega : N ≤ L) Nat.lt_two_pow_self.le
    have hv := hf.trans (range_mono hu)
    refine ⟨shelf F L,freeze_eq hf (shelf_sub _ _) ?_,shelf_cap hv hc h,
      L,by unfold L; omega,shelf_push (by unfold L; omega) _⟩
    intro x hx hh
    rw [← shelf_freeze hv]
    exact mem_inter.mpr ⟨hx,mem_range.mpr (hh.trans_le hu)⟩
  refine (generic hp).mono ?_
  intro x hx
  apply frequently_atTop.mpr
  intro j
  obtain ⟨F,⟨L,hl,hh⟩,hf⟩ := hx j
  exact ⟨L,hl,hh.mono hf⟩

lemma generic_walls (hc : 4 ≤ c) (φ : ℕ → ℕ) :
    ∀ᶠ x in _root_.residual (Space c), ∃ᶠ M in atTop,
      wall (sequence x) M (2^(M+φ M)*M) := by
  let P (j : ℕ) (F : Finset ℕ) := ∃ M ≥ j, wall F M (2^(M+φ M)*M)
  have hp (j : ℕ) : extendible c (P j) := by
    intro N F hf h
    let M := N+j
    let H := 2^(M+φ M)*M
    have he := hf.trans (range_mono (Nat.le_add_right N j))
    obtain ⟨G,hg,h',hu,ht⟩ := Prepared.batch_from (outside_room M H) hc
      (F := F) ⟨enclosed he H,h⟩ N (range H).powerset
    exact ⟨G,freeze_eq hf hg h',hu.cap,M,Nat.le_add_left _ _,
      fun T h => ht _ (mem_powerset.mpr h)⟩
  refine (generic hp).mono ?_
  intro x hx
  apply frequently_atTop.mpr
  intro j
  obtain ⟨F,⟨M,hl,hh⟩,hf⟩ := hx j
  exact ⟨M,hl,hh.mono hf⟩

theorem generic_clusters (hh : 0 < h) (hf : Scalable h K f) :
    ∀ᶠ x in _root_.residual (Space (Clusters.ceiling h K)),
      ∃ᶠ X in atTop, ∀ i < h, 1 - (372:ℝ)/(K+6) ≤
        (sequence x+sequence x).partialDensity Set.univ (X*f X^i) := by
  let P (j : ℕ) (F : Finset ℕ) := ∃ X > j, Clusters.threshold h K < f X ∧ Good h K X (f X) F
  have hp (j : ℕ) : extendible (Clusters.ceiling h K) (P j) := by
    intro N F h₁ h₂
    let R := N+j+7
    have hr : 7 ≤ R := by unfold R; omega
    have hn : N ≤ R := by unfold R; omega
    obtain ⟨X,hx,h₃,h₄⟩ := hf R
    obtain ⟨G,hg,h₅,h₆,h₇⟩ :=
      Clusters.extend hh h₃ hr h₄ (h₁.trans (range_mono hn)) h₂
    exact ⟨G,freeze_eq h₁ hg (fun x h h' => h₅ x h (by omega)),h₆,
      X,by unfold R at hx; omega,h₃,h₇⟩
  refine (generic hp).mono ?_
  intro x hx
  apply frequently_atTop.mpr
  intro j
  obtain ⟨F,⟨X,hx,ht,hg⟩,hu⟩ := hx j
  exact ⟨X,hx.le,fun _ hi => good_density (A := sequence x) hg (fun _ ha => hu ha)
    (Nat.zero_lt_of_lt hx) (ratio_pos ht) hi⟩

end Erdos749.Trap
