import Erdos749.ApexConstraints

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

variable {whole : Bool}
open Packets

/-- A real-polynomial certificate. Its identity need hold only on
inputs obeying the caps, and is evaluated on *actual* hole bits.
Different terms can use completely different windows. -/
structure Proof (whole : Bool) (k C n d s : ℕ) where
  size : ℕ
  tests : ℕ → Script
  targets : ℕ → V
  degree : ∀ i ∈ range size, Low n d (2^s) (tests i)
  width : ∀ i ∈ range size, (targets i).card ≤ 2^(Apex.width d s)
  valid : ∀ i ∈ range size, Local whole k C n (targets i) (tests i)
  identity : ∀ F ⊆ range n, Bounds whole C n F →
    ∑ i ∈ range size, actual n (tests i) F = -1

theorem Proof.sound (h : Proof whole k C n d s) :
    ¬ ∃ F ⊆ range n, Bounds whole C n F ∧ Allowed k n (holes F n) := by
  rintro ⟨F,hF,hb,ha⟩
  have he : 0 ≤ ∑ i ∈ range h.size, actual n (h.tests i) F :=
    sum_nonneg fun i hi => (h.valid i hi).valid hF hb ha
  rw [h.identity _ hF hb] at he
  norm_num at he

theorem Proof.failed (h : Proof false k C n d s) : ¬FiniteTest.test k C n :=
  mt (exact_test _ _ _).mp h.sound

theorem Ready.no_proof {L : Form} (h : Ready d s L) (hc : price d s ≤ C) :
    ¬ Nonempty (Proof whole k C n d s) := by
  rintro ⟨p⟩
  have he : cut L n (∑ i ∈ range p.size, actual n (p.tests i)) =
      cut L n (-(fun _ => 1 : M)) := by
    apply h.support
    intro F hF hf
    rw [Finset.sum_apply]
    exact p.identity F hF (fun m _ => (hf m).trans hc)
  rw [map_sum,map_neg,h.unit] at he
  have hg : 0 ≤ ∑ i ∈ range p.size, cut L n (actual n (p.tests i)) := by
    refine sum_nonneg fun i hi => h.positive (p.degree i hi) (p.width i hi) ?_
    intro F hf
    exact (p.valid i hi).empty (hf.raise hc)
  linarith

/-- A simultaneous degree/window lower bound at every horizon,
even with a global cap identity and no allowance for early misses. -/
theorem no_proof (whole : Bool) (k n : ℕ) (hc : price d s ≤ C) :
    ¬ Nonempty (Proof whole k C n d s) := by
  obtain ⟨_,h⟩ := supply d s
  exact h.no_proof hc

end Erdos749.Moment.Apex
