import Erdos749.VelaRows

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Vela

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

  {μ β : ℝ}
  {w : Draw}

lemma spent_price (h : Stocked a N R δ σ ρ K Ω τ) (m n U) (b : M) :
    ∑ X ∈ mini N m U, ∑ Y ∈ mini N m U, |b X*b Y| * debt a m n X Y ≤
      32*τ*K^6*norm2 a (mini N m U) b := by
  let C := mini N m U
  have hh := two_rows (f:=debt a m n) (C:=C) (D:=C) (debt_nn _ _ _)
    (fun _ hx => bad_row h.cap n hx) (fun _ hy => bad_column h.cap n hy) b b τ
  have hc := mul_le_mul_of_nonneg_right h.thin
    (mul_nonneg (by positivity : 0 ≤ K^6) (norm2_nn a C b))
  apply le_of_mul_le_mul_left _ h.pos
  change τ * (∑ X ∈ C, ∑ Y ∈ C, |b X*b Y| * debt a m n X Y) ≤ τ * (32*τ*K^6*norm2 a C b)
  linarith only [hh,hc]

lemma base_price (h : Stocked a N R δ σ ρ K Ω τ) (m U) (b : M) :
    2412*σ* (∑ X ∈ mini N m U, ∑ Y ∈ mini N m U, |b X*b Y| * wt a (X ∪ Y)) ≤
      77184*τ*K^6*norm2 a (mini N m U) b := by
  let C := mini N m U
  have hh := two_rows (f:=fun X Y => wt a (X ∪ Y)) (C:=C) (D:=C) (fun _ _ => wt_pos _ _)
    (fun _ hx => full_row h.cap hx) (fun Y hy => by
      simp_rw [union_comm _ Y]; exact full_row h.cap hy) b b 1
  have he : σ ≤ τ := h.cap.tiny.trans (h.thin.trans
    (pow_le_of_le_one h.pos.le h.small (by decide)))
  have ht := mul_le_mul_of_nonneg_right he
    (mul_nonneg (by positivity : 0 ≤ K^6) (norm2_nn a C b))
  have hg := mul_le_mul_of_nonneg_left hh h.cap.pos.le
  unfold C at *
  linarith only [ht,hg]

lemma total_price (h : Stocked a N R δ σ ρ K Ω τ) (m n U) (b : M) :
    ∑ X ∈ mini N m U, ∑ Y ∈ mini N m U, |b X*b Y| *
        (2412*σ*wt a (X ∪ Y) + 12*(debt a m n X Y + debt a m n Y X)) ≤
      80000*τ*K^6*norm2 a (mini N m U) b := by
  let C := mini N m U
  have hh := spent_price h m n U b
  have hj : ∑ X ∈ C, ∑ Y ∈ C, |b X*b Y| * debt a m n Y X ≤ 32*τ*K^6*norm2 a C b := by
    rw [sum_comm]
    apply le_trans _ hh
    exact le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (b _) (b _)])
  have he (X Y : V) :
      |b X*b Y| * (2412*σ*wt a (X ∪ Y) + 12*(debt a m n X Y + debt a m n Y X)) =
        2412*σ*(|b X*b Y| * wt a (X ∪ Y)) +
        12*(|b X*b Y| * debt a m n X Y + |b X*b Y| * debt a m n Y X) := by ring
  simp_rw [he,sum_add_distrib,← Finset.mul_sum,sum_add_distrib]
  have hk := h.pos;have hn := norm2_nn a C b
  have hx : 0 ≤ τ*K^6*norm2 a C b := by positivity
  unfold C at *
  linarith only [hh,hj,hx,base_price h m U b]

lemma raw_error (h : Band (a.total n) β) (st : Stocked a N R δ σ ρ K Ω τ)
    (hs : range N ⊆ range L) (hn : n < L) (hm : m < L) (hu : U ∈ six N) (b : M) :
    -(80000*τ*K^6*norm2 a (mini N m U) b) ≤
      Mosaic.E a R (range L) (tilt n β * (Sextet.raw (mini N m U) b)^2) := by
  let C := mini N m U
  let H := guide h m U
  let J := amplitude (Mosaic.E a R (range L)) (tilt n β)
  have he : check C b H - check C b J ≤ 80000*τ*K^6*norm2 a C b := by
    unfold check
    rw [← sum_sub_distrib]
    apply le_trans _ (total_price st m n U b)
    refine sum_le_sum fun X hx => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun Y hy => ?_
    rw [← mul_sub]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_sub_comm]
    exact mul_le_mul_of_nonneg_left (discrepancy h st hx hy hs hn) (abs_nonneg _)
  rw [amplitudes]
  have hh : 0 ≤ check C b H := guide_psd h st hm hs hu b
  change -(80000*τ*K^6*norm2 a C b) ≤ check C b J
  linarith only [he,hh]

end Erdos749.Moment.Vela
