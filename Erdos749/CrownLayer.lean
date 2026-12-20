import Erdos749.CrownFrame

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


def rays (N : ℕ) (I : V) := (six N).filter (Hook I)

def pulse (a : Coin) (N : ℕ) (I : V) (b : M) := ∑ Y ∈ rays N I, wt a Y * b Y

def link (I Y Z : V) := Hook I Y ∧ Hook I Z

def common (Y Z : V) := (tags Y).filter (fun I => link I Y Z)

def shadow (a : Coin) (Y Z : V) := weightSum a (common Y Z)

lemma common_iff : I ∈ common Y Z ↔ Hook I Y ∧ Hook I Z :=
  ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨h.1.listed,h⟩⟩

lemma shadow_sym (a : Coin) (X Y : V) : shadow a X Y = shadow a Y X := by
  have he : common X Y = common Y X := by ext; simp only [common_iff,and_comm]
  rw [shadow,shadow,he]

lemma shadow_nn (a : Coin) (X Y : V) : 0 ≤ shadow a X Y :=
  sum_nonneg fun _ _ => wt_pos a _

def blanket (a : Coin) (N : ℕ) (b : M) :=
  ∑ X ∈ six N, ∑ Y ∈ six N, b X*b Y*(wt a X*wt a Y*shadow a X Y)

/-- Regroup all pairs of columns sharing the same two anchors. -/
lemma rank_sum (a : Coin) (N : ℕ) (b : M) :
    blanket a N b = ∑ I ∈ six (2*N+1), wt a I * pulse a N I b ^ 2 := by
  have he (X Y) (hx : X ∈ six N) :
      shadow a X Y = ∑ I ∈ six (2*N+1), if Hook I X ∧ Hook I Y then wt a I else 0 := by
    have hh : common X Y = (six (2*N+1)).filter (fun I => Hook I X ∧ Hook I Y) := by
      ext I
      rw [common_iff,mem_filter]
      exact ⟨fun h => ⟨small_iff.mpr ⟨h.1.within (small_iff.mp hx).1,
        h.1.two.trans_le (by decide)⟩,h⟩,And.right⟩
    rw [shadow,weightSum,hh,sum_filter]
  unfold blanket
  simp only [pulse,sq,rays,sum_filter,mul_sum,sum_mul]
  rw [sum_comm (s := six (2*N+1))]
  refine sum_congr rfl fun X hx => ?_
  rw [sum_comm]
  refine sum_congr rfl fun Y _ => ?_
  rw [he X Y hx,mul_sum,mul_sum]
  refine sum_congr rfl fun I _ => ?_
  by_cases h : Hook I X <;> by_cases g : Hook I Y <;> simp [h,g]
  ring

lemma off_sum (a : Coin) (hr : 12 ≤ R) (hs : range N ⊆ S) (b : M) :
    wideNorm a N R S b = Mosaic.E a R S (poly a (six N) b ^ 2) +
      ∑ I ∈ six N, wt a I * b I * pulse a N I b := by
  rw [sq,gram_eq,wideNorm]
  have he (X) (hx : X ∈ six N) : X ⊆ S := (small_iff.mp hx).1.trans hs
  have hh (X) (hx : X ∈ six N) :
      ∑ Y ∈ six N, b X*b Y*cold a R S X Y =
      ∑ Y ∈ six N, (b X*b Y*matrix a R S X Y +
        (b X*b Y*half a X Y + b Y*b X*half a Y X)) := by
    refine sum_congr rfl fun Y hy => ?_
    rw [entry_eq a hr (he _ hx) (he _ hy)]
    ring
  rw [sum_congr rfl hh]
  simp only [sum_add_distrib]
  congr 1
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun X _ => ?_
  rw [← sum_add_distrib,pulse,rays,sum_filter,mul_sum]
  refine sum_congr rfl fun Y _ => ?_
  by_cases h : Hook X Y <;> simp [half,h]
  ring

lemma pulse_charge (a : Coin) (N : ℕ) (b : M) (ht : 0 < τ) :
    ∑ I ∈ six N, wt a I * b I * pulse a N I b ≤
      τ*norm2 a (six N) b + τ⁻¹*blanket a N b := by
  rw [rank_sum]
  have hs : six N ⊆ six (2*N+1) := by
    intro I hI
    obtain ⟨hx,hh⟩ := small_iff.mp hI
    exact small_iff.mpr ⟨hx.trans (range_mono (by omega)),hh⟩
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (f := fun I => wt a I * pulse a N I b ^ 2)
      (fun I _ _ => mul_nonneg (wt_pos a I) (sq_nonneg _))) (by positivity)))
  rw [norm2,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun I _ => ?_
  apply le_of_mul_le_mul_left _ ht
  field_simp
  nlinarith only [mul_nonneg (wt_pos a I) (sq_nonneg (τ*b I-pulse a N I b)),
    mul_nonneg (wt_pos a I) (sq_nonneg (τ*b I+pulse a N I b))]

/-- The nonlocal part of the degree-six square is paid by a sum of
rank-one terms. A separate argument will symmetrize these terms into
one Boolean functional and remove the forbidden unions. -/
theorem Frame.add_rank (h : Frame a N R δ σ ρ K Ω τ) (b : M) :
    3*τ*norm2 a (six N) b ≤
      Mosaic.E a R (range N) (poly a (six N) b ^ 2) + τ⁻¹*blanket a N b := by
  let L := 2*N+1
  have hs : range N ⊆ range L := range_mono (by unfold L;omega)
  have he : (fun F => (poly a (six N) b ^ 2) (range N ∩ F)) = poly a (six N) b ^ 2 := by
    ext F
    simp only [Pi.pow_apply,Sextet.poly,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,wick]
    congr 1
    refine sum_congr rfl fun X hx => ?_
    congr 1
    refine prod_congr rfl fun i hi => ?_
    simp [bit,(small_iff.mp hx).1 hi]
  have hh := h.coercive b
  rw [off_sum a (by have := h.room;omega) hs] at hh
  rw [← projective a hs,he]
  linarith only [hh,pulse_charge a N b h.pos]

end Erdos749.Moment.Crown
