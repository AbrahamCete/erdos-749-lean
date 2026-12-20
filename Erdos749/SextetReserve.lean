import Erdos749.SextetObservable
import Erdos749.SextetSurjective

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {b c : M} {τ : ℝ}

structure Ready (a : Coin) (N R : ℕ) (δ σ K τ : ℝ) : Prop where
  size : Size a N σ K
  stock : Stock a 1 R δ σ
  room : 22 ≤ R
  pos : 0 < τ
  small : τ ≤ 1
  thin : σ ≤ τ^2
  budget : 16*τ*K^24 ≤ δ^2

/-- Allow the completion estimate, the Schur test and the local stock
to have different sources (and different small parameters). -/
structure Funded (a : Coin) (N R : ℕ) (δ σ ρ K τ : ℝ) : Prop where
  size : Rates a N ρ K
  credit : Credit a N R K τ
  stock : Stock a 1 R δ σ
  room : 22 ≤ R
  pos : 0 < τ
  small : τ ≤ 1
  thin : ρ ≤ τ^2
  budget : 16*τ*K^24 ≤ δ^2

lemma Ready.funded (h : Ready a N R δ σ K τ) : Funded a N R δ σ σ K τ :=
  ⟨h.size.rates,h.size.credit (by have := h.room;omega) h.pos h.thin,h.stock,h.room,
    h.pos,h.small,h.thin,h.budget⟩

lemma atom_reserve (h : Stock a 1 R δ σ) (hr : 22 ≤ R)
    (hn : n < L) (hx : X ⊆ range L) (hc : X.card ≤ 6) :
    δ^2/2 * wt a X ≤ Mosaic.E a R (range L) (atom {n} ∅ X) := by
  have hh : ({n} : V) ⊆ range L := singleton_subset_iff.mpr (mem_range.mpr hn)
  have he := atom_error h.toSparse h.small_loss hh hx
    (empty_subset _) (disjoint_empty_left _) (by simp; omega)
  have hf : Mosaic.Safe X := fun m => (no_more X m).trans (by omega)
  have hm := main_lower h.toSparse (T := {n}) (s := 1) (by simp) hf
  have hg : Mosaic.weight a X = wt a X := by
    have hu : ¬ Octa.Balanced X := fun b => by
      have := (Quint.balanced_iff.mp b).1;omega
    rw [Mosaic.weight,small_mass (by omega),ite_eq_right hu,mul_one]
  rw [hg,pow_one] at hm
  simp only [Mosaic.order,card_singleton,Nat.mul_one,
    Mosaic.charge,card_empty,Nat.cast_zero,mul_zero,zero_mul,add_zero,hg] at he
  have hr' := h.room
  rw [Nat.mul_one,pow_one,Mosaic.amt] at hr'
  linarith only [hm,(abs_le.mp he).1,mul_le_mul_of_nonneg_right hr' (wt_pos a X),
    mul_nonneg (sq_nonneg δ) (wt_pos a X)]

lemma expectation (h : Stock a 1 R δ σ) (hr : 22 ≤ R)
    (hn : n < L) (hs : range N ⊆ range L) (hu : U ∈ six N) (b : M) :
    δ^2/2 * norm2 a (block N n U) (subtotal (block N n U) b) ≤
      Mosaic.E a R (range L) (raw (block N n U) b ^ 2) := by
  have hh : ({n} : V) ⊆ range L := singleton_subset_iff.mpr (mem_range.mpr hn)
  have hu' := small_iff.mp hu
  obtain ⟨v,hv,he⟩ := h.patches hh (by simp) (hu'.1.trans hs) (by
    simp; have := hu'.2; omega)
  have h1 : Mosaic.E a R (range L) (lower n (block N n U) b) ≤
      Mosaic.E a R (range L) (raw (block N n U) b ^ 2) := by
    rw [he _ (lower_read n L N U b),he _ (raw_read n L N U b)]
    exact hv.mono fun F _ => lower_bound n N U F b
  apply le_trans _ h1
  rw [norm2,Finset.mul_sum,lower,map_sum]
  refine sum_le_sum fun X hX => ?_
  have hx := small_iff.mp (block_iff.mp hX).1
  rw [map_smul,smul_eq_mul,← mul_assoc,mul_comm _ (Mosaic.E a R (range L) _)]
  exact mul_le_mul_of_nonneg_right (atom_reserve h hr hn (hx.1.trans hs) hx.2) (sq_nonneg _)

/-- The uncentred square has a reserve to pay both the change of basis and
all of the nonlocal interactions left between assigned classes. -/
lemma Rates.raw_square {ρ : ℝ} (h : Rates a N ρ K)
    (stock : Stock a 1 R δ σ) (room : 22 ≤ R) (pos : 0 < τ) (budget : 16*τ*K^24 ≤ δ^2)
    (hn : n < L)
    (hs : range N ⊆ range L) (hu : U ∈ six N) (b : M) :
    8*τ*K^14 * norm2 a (block N n U) b ≤
      Mosaic.E a R (range L) (raw (block N n U) b ^ 2) := by
  have hk := h.kp
  have ht := pos
  have hw := norm2_nn a (block N n U) (subtotal (block N n U) b)
  apply le_trans _ (expectation stock room hn hs hu b)
  apply (mul_le_mul_of_nonneg_left (h.restore hu n b) (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [budget]) hw

lemma Funded.raw_square {ρ : ℝ} (h : Funded a N R δ σ ρ K τ) (hn : n < L)
    (hs : range N ⊆ range L) (hu : U ∈ six N) (b : M) :
    8*τ*K^14 * norm2 a (block N n U) b ≤
      Mosaic.E a R (range L) (raw (block N n U) b ^ 2) :=
  h.size.raw_square h.stock h.room h.pos h.budget hn hs hu b

lemma Ready.raw_square (h : Ready a N R δ σ K τ) (hn : n < L)
    (hs : range N ⊆ range L) (hu : U ∈ six N) (b : M) :
    8*τ*K^14 * norm2 a (block N n U) b ≤
      Mosaic.E a R (range L) (raw (block N n U) b ^ 2) :=
  h.funded.raw_square hn hs hu b

end Erdos749.Moment.Sextet
