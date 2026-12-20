import Erdos749.SextetBook

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {b c : M} {τ : ℝ}

open Prism
variable {r ε : ℝ} {M : ℕ}

lemma harmonic_step (i : ℕ) :
    1/((i:ℝ)+1) ≤ 2*(log ((i:ℝ)+2) - log ((i:ℝ)+1)) := by
  let x := (i:ℝ)+1
  let y := (i:ℝ)+2
  have hp : 0 < x := by unfold x;positivity
  have hq : 0 < y := by unfold y;positivity
  have hh := log_le_sub_one_of_pos (div_pos hp hq)
  rw [log_div hp.ne' hq.ne'] at hh
  have he : x/y-1 = -(1/y) := by
    field_simp
    unfold x y
    ring
  have hu : 1/x ≤ 2*(1/y) := by
    field_simp
    unfold x y
    linarith [(Nat.cast_nonneg (α := ℝ) i)]
  change 1/x ≤ 2*(log y - log x)
  linarith

lemma harmonic_total (H : ℕ) :
    ∑ i ∈ range H, 1/((i:ℝ)+1) ≤ 2*log ((H:ℝ)+1) := by
  have hh := sum_le_sum (s := range H) (fun i _ => harmonic_step i)
  apply hh.trans
  rw [← Finset.mul_sum]
  have he : (∑ i ∈ range H, (log ((i:ℝ)+2) - log ((i:ℝ)+1))) =
      log ((H:ℝ)+1) := by
    simpa [add_assoc,one_add_one_eq_two] using
      sum_range_sub (fun i : ℕ => log ((i:ℝ)+1)) H
  rw [he]

lemma pulse_price {t : Tile ε (δ^2)} (ht : Pattern (2-64*δ) r t a)
    (hL : t.L = M^2*L) (hU : M^2 ≤ t.U) (hδ : 0 < δ) (i : ℕ) :
    a.p i ^ 2 ≤ 4*L * (1/((i:ℝ)+1)) := by
  have hc : (i:ℝ)+1 ≤ t.L*((i/t.L:ℕ)+1:ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ i t.Lpos
  have hu : 0 < (t.U:ℝ) := by exact_mod_cast t.Upos
  have hl : (t.L:ℝ) ≤ t.U * L := by
    exact_mod_cast (show t.L ≤ t.U * L from hL.le.trans (Nat.mul_le_mul_right _ hU))
  have hs : r^2*t.L ≤ 4*L := by
    rw [ht.scale,div_mul_eq_mul_div,div_le_iff₀ hu]
    nlinarith only [hl,mul_nonneg hδ.le (Nat.cast_nonneg (α := ℝ) t.L)]
  have he := pulse_size t.L i t.S
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.1 he.2 2)
    (show (0:ℝ) ≤ (i/t.L:ℕ)+1 by positivity)
  have hc' := hh.trans (central_sq _)
  rw [ht.price,mul_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left hc (by positivity :
    0 ≤ r^2 * pulse t.L t.S i ^ 2)).trans
  apply le_trans _ hs
  linarith only [mul_le_mul_of_nonneg_left hc' (show 0 ≤ r^2*t.L by positivity)]

lemma profile_price {t : Tile ε (δ^2)} (ht : Pattern (2-64*δ) r t a)
    (hL : t.L = M^2*L) (hU : M^2 ≤ t.U) (hδ : 0 < δ) (H : ℕ) :
    ∑ i ∈ range H, a.p i ^ 2 ≤ 8*L*log ((H:ℝ)+1) := by
  apply (sum_le_sum (fun i _ => pulse_price ht hL hU hδ i)).trans
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (harmonic_total H) (by positivity : 0 ≤ 4*(L:ℝ))).trans_eq
    (by ring)

end Erdos749.Moment.Sextet
