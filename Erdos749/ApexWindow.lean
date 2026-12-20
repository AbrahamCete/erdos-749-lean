import Erdos749.ApexOracle
import Erdos749.ApexCore

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

/-! Genuine window laws on the vertex bits, allowing checks past
the horizon for the global cap. They need not be mutually consistent
except on the prescribed low moments. -/

def Check (C n : ℕ) (T F : V) :=
  F ⊆ range n ∧ ∀ m ∈ T, Mosaic.r F m ≤ C ∧ (m < n → 0 < Mosaic.r F m)

structure Window (C d n : ℕ) (T : V) (p : ℕ → ℝ) (P : Form) : Prop where
  positive : ∀ {f : M}, (∀ F, Check C n T F → 0 ≤ f F) → 0 ≤ P f
  unit : P (fun _ => 1) = 1
  read : ∀ {X : V}, X ⊆ range n → X.card ≤ d → P (Marked.test X) = ∏ i ∈ X, p i

def bill (d s : ℕ) := 1060*(d+s)+4307

lemma check (he : Joint.valid d s 0 T F) (n) :
    Check (bill d s) n T (F ∩ range n) := by
  refine ⟨inter_subset_right,fun m hm => ?_⟩
  have hh := he m hm
  rw [good,Joint.cap_formula,add_zero] at hh
  refine ⟨(Mosaic.rmono inter_subset_left m).trans hh.2,?_⟩
  intro hl
  obtain ⟨i,hi,j,hj,hij⟩ := mem_image₂.mp (Mosaic.rpos hh.1)
  rw [← trail_card]
  exact card_pos.mpr ⟨i,mem_trail.mpr ⟨mem_inter.mpr ⟨hi,mem_range.mpr (by omega)⟩,
    j,mem_inter.mpr ⟨hj,mem_range.mpr (by omega)⟩,hij⟩⟩

def average (N n : ℕ) (u : V → ℝ) : Form where
  toFun f := ∑ F ∈ (range N).powerset, u F*f (F ∩ range n)
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem window (d n) (ht : T.card ≤ 2^s) :
    ∃ P, Window (bill d s) d n T (Joint.draw d s 0).p P := by
  let N := n + T.sup id + 1
  have hu : T ⊆ range N := by
    intro i hi
    have hh : i ≤ T.sup id := le_sup (f := id) hi
    rw [mem_range]
    unfold N
    omega
  obtain ⟨u,hp,h₁,h₀,_,hD⟩ := Joint.joint_marginals d 0 hu ht
  refine ⟨average N n u,?_,?_,?_⟩
  · intro f hf
    change 0 ≤ ∑ F ∈ (range N).powerset, u F*f (F ∩ range n)
    apply sum_nonneg
    intro F _
    by_cases he : Joint.valid d s 0 T F
    · exact mul_nonneg (hp F) (hf _ (check he n))
    rw [h₀ F he,zero_mul]
  · simpa [average] using h₁
  intro X hx hc
  rw [← hD X (hx.trans (range_mono (by unfold N;omega))) hc]
  change (∑ F ∈ (range N).powerset, u F*Marked.test X (F ∩ range n)) = _
  refine sum_congr rfl fun F _ => ?_
  have he : X ⊆ F ∩ range n ↔ X ⊆ F :=
    ⟨fun g => g.trans inter_subset_left,fun g => subset_inter g hx⟩
  simp [Marked.test,he]

lemma Window.cong {P : Form} {p : ℕ → ℝ} (h : Window C d n T p P)
    {f g : M} (hh : ∀ F, Check C n T F → f F = g F) : P f = P g := by
  have he := h.positive (f := f - g) (fun F hf => by simp [hh _ hf])
  have hg := h.positive (f := g - f) (fun F hf => by simp [hh _ hf])
  rw [map_sub] at he hg
  linarith

lemma Check.full (h : Check C n (range (2*n)) D) : cap C D := by
  intro i
  by_cases hi : i < 2*n
  · exact (h.2 i (mem_range.mpr hi)).1
  by_contra! hh
  obtain ⟨a,ha,b,hb,he⟩ := mem_image₂.mp (Mosaic.rpos (Nat.zero_lt_of_lt hh))
  have := mem_range.mp (h.1 ha)
  have := mem_range.mp (h.1 hb)
  omega

end Erdos749.Moment.Apex
