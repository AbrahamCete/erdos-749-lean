import Erdos749.OctaLocal

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Octa

/-! A degree-eight sum-of-squares barrier at ordered cap nine.
No coefficient bounds, fixed finite grid or asymptotic regularity
of the proposed certificates are assumed. -/

variable {a : Coin} {n N L : ℕ} {e : ℕ → ℝ} {b : ℝ}

/-- The local inequality is tested on *all* sets respecting this
one target's upper cap. Targets past N may also be used. -/
def Minorant (N L n : ℕ) (f : M) :=
  MarkedPoly n L f ∧ ∀ F, Exposure.Budget 9 n L F →
    f F ≤ if n < N then Exposure.miss n F else 0

/-- A deterministic polynomial proof of a lower bound b for the
number of holes below N, with arbitrary finite ambient length L. -/
def Certificate (N L : ℕ) (b : ℝ) :=
  ∃ (f : ℕ → M) (k : ℕ) (P : ℕ → M),
    (∀ n < L, Minorant N L n (f n)) ∧ (∀ i < k, Exposure.Polynomial 4 L (P i)) ∧
    ∀ F ⊆ range L, (∑ n ∈ range L, f n F) = b + ∑ i ∈ range k, (P i F)^2

/-- Check the meaning of the certificate, independently of the dual argument. -/
theorem Certificate.sound (h : Certificate N L b) (hN : N ≤ L) {F : V}
    (hF : F ⊆ range L) (hc : ∀ n < L, sumRep (↑F : Set ℕ) n ≤ 9) :
    b ≤ ((range N).filter (fun n => sumRep (↑F : Set ℕ) n = 0)).card := by
  obtain ⟨f,k,P,hf,_,he⟩ := h
  have hh : (range L).filter (· < N) = range N := by ext; simp; omega
  calc
    _ ≤ b + ∑ i ∈ range k, (P i F)^2 := le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)
    _ = _ := (he _ hF).symm
    _ ≤ ∑ n ∈ range L, if n < N then Exposure.miss n F else 0 :=
      sum_le_sum fun n hn => (hf n (mem_range.mp hn)).2 _ ⟨hF,hc n (mem_range.mp hn)⟩
    _ = _ := by rw [← sum_filter,hh]; unfold Exposure.miss; rw [sum_boole]

lemma Ready.one (h : Ready a e) (hn : n < L) {f : M} (hf : Minorant N L n f) :
    E a (range L) f ≤ if n < N then e n else 0 := by
  obtain ⟨v,hv,he⟩ := h.2 n
  rw [hv.polynomial hn hf.1]
  split_ifs with hN
  · refine ((hv.cap hn).mono (f := f) (g := Exposure.miss n) ?_).trans
      ((hv.missed _).trans he)
    exact fun F hF => by simpa only [ite_eq_left hN] using hf.2 F hF
  · rw [← (restore a n L v).const 0]
    exact (hv.cap hn).mono fun F hF => by simpa only [ite_eq_right hN] using hf.2 F hF

lemma Ready.dual (h : Ready a e) (hN : N ≤ L) (hc : Certificate N L b) :
    b ≤ ∑ n ∈ range N, e n := by
  obtain ⟨f,k,P,hf,hP,he⟩ := hc
  have hh : E a (range L) (∑ n ∈ range L, f n) =
      E a (range L) ((fun _ => b) + ∑ i ∈ range k, P i ^ 2) := by
    apply cong
    intro F hF
    simpa only [Finset.sum_apply,Pi.add_apply,Pi.pow_apply] using he F hF
  rw [map_sum,map_add,constant,map_sum] at hh
  have ht : (range L).filter (· < N) = range N := by ext; simp; omega
  calc
    _ ≤ b + ∑ i ∈ range k, E a (range L) (P i ^ 2) :=
      le_add_of_nonneg_right (sum_nonneg fun i hi => (h.1 L).square (hP i (mem_range.mp hi)))
    _ = _ := hh.symm
    _ ≤ ∑ n ∈ range L, if n < N then e n else 0 :=
      sum_le_sum fun n hn => h.one (mem_range.mp hn) (hf n (mem_range.mp hn))
    _ = _ := by rw [← sum_filter,ht]

/-- At cap nine no positive density gap follows from such certificates.
This does not assert existence of any actual set satisfying the cap. -/
theorem no_eighth {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ L ≥ N, ∀ b, Certificate N L b → b < ε*N := by
  obtain ⟨a,e,z,hz,h,he⟩ := arbitrarily_small hε
  filter_upwards [he.cesaro.eventually_lt_const hz,eventually_gt_atTop 0] with N hn hn'
  intro L hL b hc
  rw [← div_eq_inv_mul,div_lt_iff₀ (by positivity)] at hn
  exact (h.dual hL hc).trans_lt hn

end Erdos749.Moment.Octa
