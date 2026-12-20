import Erdos749.SextetRows

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {b c : M} {τ : ℝ}

def norm2 (a : Coin) (C : Finset V) (b : M) := ∑ X ∈ C, wt a X * b X ^ 2
def poly (a : Coin) (C : Finset V) (b : M) := ∑ X ∈ C, b X • wick a X

lemma norm2_nn (a : Coin) (C b) : 0 ≤ norm2 a C b :=
  sum_nonneg fun X _ => mul_nonneg (wt_pos a X) (sq_nonneg _)

lemma gram_eq (a : Coin) (R S C D b c) :
    Mosaic.E a R S (poly a C b * poly a D c) =
      ∑ X ∈ C, ∑ Y ∈ D, b X * c Y * matrix a R S X Y := by
  rw [poly,poly,Finset.sum_mul,map_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [Finset.mul_sum,map_sum]
  refine sum_congr rfl fun Y _ => ?_
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,smul_eq_mul,matrix]

lemma weighted_sum {f : V → V → ℝ} {D : Finset V} {u : ℝ} {g : V → ℝ}
    (h : ∀ X ∈ C, ∑ Y ∈ D, f X Y ≤ u * g X) (b : M) :
    (∑ X ∈ C, ∑ Y ∈ D, f X Y * b X ^ 2) ≤ u * ∑ X ∈ C, g X * b X ^ 2 := by
  rw [Finset.mul_sum]
  refine sum_le_sum fun X hX => ?_
  rw [← Finset.sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h X hX) (sq_nonneg _)

lemma two_rows {f : V → V → ℝ} {D : Finset V} {u v : ℝ}
    (hf : ∀ X Y, 0 ≤ f X Y)
    (hu : ∀ X ∈ C, ∑ Y ∈ D, f X Y ≤ u * wt a X)
    (hv : ∀ Y ∈ D, ∑ X ∈ C, f X Y ≤ v * wt a Y)
    (b c : M) (τ : ℝ) :
    2*τ*(∑ X ∈ C, ∑ Y ∈ D, |b X * c Y| * f X Y) ≤
      u * norm2 a C b + τ^2 * (v * norm2 a D c) := by
  calc
    _ ≤ ∑ X ∈ C, ∑ Y ∈ D, (f X Y * b X ^ 2 + τ^2 * (f X Y * c Y ^ 2)) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun X _ => ?_
      rw [Finset.mul_sum]
      refine sum_le_sum fun Y _ => ?_
      rw [abs_mul]
      have h := mul_nonneg (hf X Y) (sq_nonneg (|b X| - τ * |c Y|))
      rw [sub_sq,mul_pow,sq_abs,sq_abs] at h
      linarith
    _ ≤ _ := by
      simp only [sum_add_distrib,← Finset.mul_sum]
      apply add_le_add (weighted_sum hu b)
      rw [sum_comm]
      exact mul_le_mul_of_nonneg_left (weighted_sum (f := fun Y X => f X Y) hv c) (sq_nonneg _)

lemma Size.modulus {G : Finset V} (h : Size a N σ K) (hr : 12 ≤ R)
    (hs : range N ⊆ S) (hc : C ⊆ six N) (hg : G ⊆ six N) (b c : M) (ht : 0 ≤ τ) :
    2*τ*|Mosaic.E a R S (poly a C b * poly a G c)| ≤
      K^7 * norm2 a C b + τ^2 * (K^7 * norm2 a G c) := by
  rw [gram_eq]
  have h1 (X) (hx : X ∈ C) := h.filtered hr hs (hc hx) hg (Or.inr rfl)
  have h2 (Y) (hy : Y ∈ G) :
      ∑ X ∈ C, |matrix a R S X Y| ≤ K^7 * wt a Y := by
    simp_rw [symmetric a R S _ Y]
    simpa only [one_mul] using h.filtered hr hs (hg hy) hc (Or.inr rfl)
  simp only [one_mul] at h1
  refine le_trans ?_ (two_rows (f := fun X Y => |matrix a R S X Y|) (fun _ _ =>
    abs_nonneg _) h1 h2 b c τ)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun X _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Y _ => ?_)
  rw [abs_mul]

def hot (a : Coin) (R : ℕ) (S X Y : V) :=
  if Burn X (Y \ X) then |matrix a R S X Y| else 0

lemma hot_nn (a : Coin) (R S X Y) : 0 ≤ hot a R S X Y := by
  unfold hot
  split
  · exact abs_nonneg _
  · exact le_rfl

theorem Size.priced (h : Size a N σ K) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (ht : 0 < τ) (hσ : σ ≤ τ^2) (b : M) :
    ∑ X ∈ six N, ∑ Y ∈ six N, |b X * b Y| * hot a R S X Y ≤
      τ * K^7 * norm2 a (six N) b := by
  have h1 (X) (hx : X ∈ six N) : ∑ Y ∈ six N, hot a R S X Y ≤ σ*K^7*wt a X := by
    unfold hot
    rw [← sum_filter]
    exact h.burn hr hs hx
  have h2 (Y) (hy : Y ∈ six N) : ∑ X ∈ six N, hot a R S X Y ≤ K^7*wt a Y := by
    apply le_trans _ (h.full hr hs hy)
    refine sum_le_sum fun X _ => ?_
    unfold hot
    rw [symmetric a R S X Y]
    split
    · exact le_rfl
    · exact abs_nonneg _
  have hh := two_rows (hot_nn a R S) h1 h2 b b τ
  have hk := h.kp
  have hw := norm2_nn a (six N) b
  apply le_of_mul_le_mul_left _ (show 0 < 2*τ by positivity)
  apply hh.trans
  linarith [mul_le_mul_of_nonneg_right hσ (show 0 ≤ K^7*norm2 a (six N) b by positivity)]

/-- Interface for the matrix part of the proof. A weighted (rather than
uniform) Schur argument can supply exactly the same two estimates. -/
structure Credit (a : Coin) (N R : ℕ) (K τ : ℝ) : Prop where
  modulus : ∀ {S : V} {C G : Finset V}, range N ⊆ S → C ⊆ six N → G ⊆ six N →
    ∀ b c : M, 2*τ*|Mosaic.E a R S (poly a C b * poly a G c)| ≤
      K^7 * norm2 a C b + τ^2 * (K^7 * norm2 a G c)
  priced : ∀ {S : V}, range N ⊆ S → ∀ b : M,
    ∑ X ∈ six N, ∑ Y ∈ six N, |b X * b Y| * hot a R S X Y ≤
      τ * K^7 * norm2 a (six N) b

lemma Size.credit (h : Size a N σ K) (hr : 12 ≤ R) (ht : 0 < τ) (hσ : σ ≤ τ^2) :
    Credit a N R K τ :=
  ⟨fun hs hc hg b c => h.modulus hr hs hc hg b c ht.le,
    fun hs b => h.priced hr hs ht hσ b⟩

end Erdos749.Moment.Sextet
