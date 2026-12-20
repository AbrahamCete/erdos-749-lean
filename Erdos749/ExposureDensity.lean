import Erdos749.ExposureCancel

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! Replace the hypergeometric intersection count by a law supported
on 0,...,g (prescribed mass z at zero) with the same first k factorial moments. -/

variable {S F A : Bits} {m l r j k g : ℕ} {p : ℕ → ℝ} {z : ℝ}

def hyper (m l r j : ℕ) := fall j l * fall j r / fall j m

structure Counts (k g m l r : ℕ) (z : ℝ) (p : ℕ → ℝ) : Prop where
  zero : 0 ≤ z
  left : g ≤ l
  right : g ≤ r
  fits : l+r ≤ m
  pos : ∀ i < g, 0 ≤ p i
  matchK : ∀ j ≤ k, (∑ i ∈ range g, p i * fall j (i+1)) + z*fall j 0 = hyper m l r j

def density (m l r g : ℕ) (z : ℝ) (p : ℕ → ℝ) (j : ℕ) :=
  if j ≤ g then (if j = 0 then z else p (j-1))*C m r / ways m l r j else 0

lemma pairs_slice (S : Bits) (l : ℕ) (hj : j ≤ r) :
    (∑ F ∈ powersetCard l S, ∑ G ∈ powersetCard r S,
      if (F ∩ G).card = j then (1:ℝ) else 0) = C S.card l * ways S.card l r j := by
  rw [← C_card,← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun F hF => ?_
  obtain ⟨hf,he⟩ := mem_powersetCard.mp hF
  rw [sum_boole,← he]
  exact slice_card hf hj

lemma Counts.flip (h : Counts k g m l r z p) : Counts k g m r l z p :=
  ⟨h.zero,h.right,h.left,by rw [add_comm]; exact h.fits,h.pos,
    fun j hj => by rw [h.matchK _ hj,hyper,hyper,mul_comm (fall j l)]⟩

lemma Counts.ways_pos (h : Counts k g m l r z p) (hj : j ≤ g) : 0 < ways m l r j := by
  have hh := h.fits
  exact mul_pos (C_pos (hj.trans h.left)) (C_pos (by omega))

lemma Counts.symm (h : Counts k g m l r z p) (j) :
    density m l r g z p j = density m r l g z p j := by
  unfold density
  by_cases hj : j ≤ g
  · rw [ite_eq_left hj,ite_eq_left hj]
    have he : C m l * ways m l r j = C m r * ways m r l j := by
      have hh := pairs_slice (range m) l (hj.trans h.right)
      have hh' := pairs_slice (range m) r (hj.trans h.left)
      rw [sum_comm] at hh
      simp only [card_range] at hh hh'
      rw [← hh,← hh']
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [inter_comm]
    rw [div_eq_div_iff (h.ways_pos hj).ne' (h.flip.ways_pos hj).ne',
      mul_assoc,mul_assoc,he]
  · simp [hj]

lemma Counts.nonneg (h : Counts k g m l r z p) (j) :
    0 ≤ density m l r g z p j := by
  unfold density
  by_cases hj : j ≤ g
  · rw [ite_eq_left hj]
    have hp : 0 ≤ if j = 0 then z else p (j-1) := by
      split_ifs <;> first | exact h.zero | exact h.pos _ (by omega)
    have hc := C_pos (show r ≤ m by have := h.fits; omega)
    exact div_nonneg (mul_nonneg hp hc.le) (h.ways_pos hj).le
  · simp [hj]

lemma Counts.change (h : Counts k g S.card l r z p) (hf : F ∈ powersetCard l S)
    (hj : j ≤ k) :
    (∑ G ∈ powersetCard r S, (density S.card l r g z p (F ∩ G).card - 1) *
      fall j (F ∩ G).card) = 0 := by
  obtain ⟨hs,he⟩ := mem_powersetCard.mp hf
  simp only [sub_mul,one_mul,sum_sub_distrib,sub_eq_zero]
  rw [intersection_sum hs r j,via_slice hs r
    (fun y => density S.card l r g z p y * fall j y),he]
  have hc : fall j l * share S.card r j = hyper S.card l r j := by
    rw [share,hyper,mul_div_assoc]
  rw [hc,← h.matchK j hj,sum_range_succ',mul_add,Finset.mul_sum]
  simp only [density,Nat.succ_ne_zero,ite_false,ite_true,Nat.zero_le,Nat.succ_sub_one]
  refine congrArg₂ (· + ·) ?_ ?_
  case refine_2 =>
    have hp := h.ways_pos (Nat.zero_le g)
    field_simp
  rw [← sum_subset (range_mono h.right) (f := fun i =>
    ways S.card l r (i+1) * ((if i+1 ≤ g then
      p i * C S.card r / ways S.card l r (i+1) else 0) * fall j (i+1)))
    (by intro i _ hi; rw [mem_range] at hi; simp [show ¬i+1 ≤ g by omega])]
  refine sum_congr rfl fun i hi => ?_
  have hi' : i+1 ≤ g := mem_range.mp hi
  rw [ite_eq_left hi']
  have hp := h.ways_pos hi'
  field_simp

lemma Counts.small (h : Counts k g S.card l r z p) (hf : F ∈ powersetCard l S)
    (ha : A ⊆ S) (hc : A.card ≤ k) :
    ∑ G ∈ powersetCard r S, density S.card l r g z p (F ∩ G).card * query A G =
      C S.card r * share S.card r A.card := by
  have hh := cancel_query (mem_powersetCard.mp hf).1 ha
    (fun y => density S.card l r g z p y - 1) (fun _ hj => h.change hf hj) hc
  simp only [sub_mul,one_mul,sum_sub_distrib,query_sum ha,sub_eq_zero] at hh
  exact hh

end Erdos749.Moment.Exposure
