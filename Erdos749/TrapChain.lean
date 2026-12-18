import Erdos749.TrapFilters

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

open Packets.Clusters

variable {h K : ℕ} {f φ : ℕ → ℕ}

def span (φ : ℕ → ℕ) (M : ℕ) := 2^(M+φ M)*M

def desired (φ : ℕ → ℕ) (D : Set ℕ) :=
  ∃ᶠ M in atTop, ∀ s ∈ Icc M (M+φ M), ∀ (k : ℕ) (B : Set ℕ),
    compatible D B (k+1) → ∀ u : ℕ, (window B u (2^s)).card ≤ (2*s)^k

theorem wall.local_bound (hw : wall D M (span φ M)) (hm : 0 < M)
    (hs : s ∈ Icc M (M+φ M)) (hc : compatible D B (k+1)) (u : ℕ) :
    (window B u (2^s)).card ≤ (2*s)^k := by
  obtain ⟨hl,hh⟩ := mem_Icc.mp hs
  have ht : 2^s ≤ 2^s*M := Nat.le_mul_of_pos_right _ hm
  have hu : 2^s*M ≤ span φ M :=
    Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide) hh)
  have he : avoids (outside M (span φ M)) (k+1) (window B u (2^s)) := by
    intro T hT hp
    have hh' : T ⊆ Ico u (u+span φ M) := by
      intro x hx
      obtain ⟨hx₁,hx₂,_⟩ := mem_window.mp (hT hx)
      exact mem_Ico.mpr ⟨hx₁,by omega⟩
    obtain ⟨n,hn⟩ := hw.local hh' hp
    exact hc.test (fun _ hx => (mem_window.mp (hT hx)).2.2) hn
  have hf : window B u (2^s) ⊆ Ico u (u+2^s*M) := by
    intro x hx
    obtain ⟨hx₁,hx₂,_⟩ := mem_window.mp hx
    exact mem_Ico.mpr ⟨hx₁,by omega⟩
  exact (plateau hm hu he hf).trans (Nat.pow_le_pow_left (by omega) _)

lemma generic_desired (hc : 4 ≤ c) (φ : ℕ → ℕ) :
    ∀ᶠ x in _root_.residual (Space c), desired φ (sequence x) := by
  refine (generic_walls hc φ).mono ?_
  intro x hx
  exact (hx.and_eventually (eventually_gt_atTop 0)).mono
    fun _ ⟨hw,hm⟩ _ hs _ _ hc => wall.local_bound (φ := φ) hw hm hs hc

theorem assembled (hh : 0 < h) (hf : Scalable h K f) (φ : ℕ → ℕ) :
    ∃ D : Set ℕ, (∀ n, sumRep D n ≤ 144*(64*K+20)*(2*h+4) + 48) ∧ desired φ D ∧
      (∃ᶠ L in atTop, push D L) ∧
      ∃ᶠ X in atTop, ∀ i < h, 1 - (372:ℝ)/(K+6) ≤ (D+D).partialDensity Set.univ (X*f X^i) := by
  have hc : 4 ≤ Clusters.ceiling h K := by unfold Clusters.ceiling; omega
  have he := (generic_desired hc φ).and ((generic_push hc).and (generic_clusters hh hf))
  obtain ⟨x,hx⟩ := (dense_of_mem_residual he).nonempty
  exact ⟨sequence x,fun n => (x.property n).trans_eq (ceiling_eq _ _),hx⟩

end Erdos749.Trap
