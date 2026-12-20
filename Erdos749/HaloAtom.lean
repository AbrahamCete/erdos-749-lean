import Erdos749.HaloGate

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Halo

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

lemma reserve_atom (h : Stock a 2 R δ σ) (hr : 40 ≤ R)
    (ht : T ⊆ range L) (ht' : T.card ≤ 2) (hx : X ⊆ range L) (hc : X.card ≤ 5) :
    δ^4/2 * wt a X ≤ Mosaic.E a R (range L) (atom T ∅ X) := by
  have he := atom_error h.toSparse h.small_loss ht hx
    (empty_subset _) (disjoint_empty_left _) (by simp; omega)
  have hf : Mosaic.Safe X := fun m => (no_more X m).trans (by omega)
  have hm := main_lower h.toSparse ht' hf
  have hg : Mosaic.weight a X = wt a X := by
    have hu : ¬ Octa.Balanced X := fun b => by
      have := (Quint.balanced_iff.mp b).1;omega
    rw [Mosaic.weight,small_mass (by omega),ite_eq_right hu,mul_one]
  rw [hg] at hm
  simp only [Mosaic.order,
    Mosaic.charge,card_empty,Nat.cast_zero,mul_zero,zero_mul,add_zero,hg] at he
  have hr' := h.room
  rw [Mosaic.amt] at hr'
  have hl : 0 ≤ loss R σ := by have := h.size_pos; unfold loss; positivity
  have hw := wt_pos a X
  have hn := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 64) (Nat.mul_le_mul_left 5 ht')) hl) hw
  linarith only [hm,(abs_le.mp he).1,mul_le_mul_of_nonneg_right hr' hw,hn,
    mul_nonneg (show 0 ≤ δ^4 by positivity) hw]

lemma Gate.expectation (hg : Gate n L q) (h : Stock a 2 R δ σ) (hr : 40 ≤ R)
    (hn : n < L) (hm : m < L) (hs : range N ⊆ range L) (hu : U ∈ six N) (b : M) :
    δ^4/2 * norm2 a (mini N m U) (subtotal (mini N m U) b) ≤
      Mosaic.E a R (range L) (q * (Sextet.raw (mini N m U) b ^ 2)) := by
  have hh : ({m,n} : V) ⊆ range L :=
    insert_subset (mem_range.mpr hm) (singleton_subset_iff.mpr (mem_range.mpr hn))
  have h2 : ({m,n} : V).card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have hu' := small_iff.mp hu
  have hb : insert (n/2) U ⊆ range L :=
    insert_subset (mem_range.mpr (by omega)) (hu'.1.trans hs)
  obtain ⟨v,hv,he⟩ := h.patches hh h2 hb (by have := hu'.2;have := card_insert_le (n/2) U;omega)
  have h1 : Mosaic.E a R (range L) (floorTest m n (mini N m U) b) ≤
      Mosaic.E a R (range L) (q * (Sextet.raw (mini N m U) b ^ 2)) := by
    rw [he _ (floor_read m n L N U b),he _ (hg.reads m N U b)]
    exact hv.mono fun F hF => hg.lower m N U b hF
  apply le_trans _ h1
  rw [norm2,Finset.mul_sum,floorTest,map_sum]
  refine sum_le_sum fun X hX => ?_
  have hx := short_iff.mp (mini_iff.mp hX).1
  rw [map_smul,smul_eq_mul,← mul_assoc,mul_comm _ (Mosaic.E a R (range L) _)]
  exact mul_le_mul_of_nonneg_right (reserve_atom h hr hh h2 (hx.1.trans hs) hx.2) (sq_nonneg _)

/-- The subblock of size at most five has the same triangular inverse estimate
as the enlarged block. Only the sum over completions is restricted. -/
lemma restore_part (h : Rates a N ρ K) (hu : U ∈ six N) (hs : C ⊆ mini N m U) (b : M) :
    norm2 a C b ≤ K^10 * norm2 a C (subtotal C b) := by
  let G := C
  let F := subtotal G b
  have hc : G ⊆ six N := hs.trans ((mini_sub _ _ _).trans (short_sub _))
  have h1 (X) (hx : X ∈ G) :
      wt a X * b X ^ 2 ≤ ∑ Z ∈ below G X, K^4 * wt a X * F Z ^ 2 := by
    have hh := (small_iff.mp (hc hx)).2
    have h0 := subtotal_price hc b hx (show X.card < 7 by omega)
    have ha : (10000:ℝ)^7 ≤ K^4 := by
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h.large 4)
    apply (mul_le_mul_of_nonneg_left
      (h0.trans (mul_le_mul_of_nonneg_right ha (sum_nonneg fun _ _ => sq_nonneg _)))
      (wt_pos a X)).trans
    rw [← Finset.mul_sum]
    exact le_of_eq (by change wt a X * (K^4 * ∑ Z ∈ below G X, F Z ^ 2) = _; ring)
  apply (sum_le_sum h1).trans
  rw [← turnover (C := G) (G := G) (fun Z X => K^4 * wt a X * F Z ^ 2),
    norm2,Finset.mul_sum]
  refine sum_le_sum fun Z hZ => ?_
  have hh : above G Z ⊆ above (block N m U) Z := by
    intro X hx
    obtain ⟨hx,hh⟩ := above_iff.mp hx
    exact above_iff.mpr ⟨mini_block _ _ _ (hs hx),hh⟩
  have hm := (sum_le_sum_of_subset_of_nonneg hh (fun _ _ _ => wt_pos a _)).trans
    (h.all_weight hu (hc hZ) m)
  rw [← Finset.sum_mul,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm
    (by positivity : 0 ≤ K^4)) (sq_nonneg (F Z))).trans
  change _ ≤ K^10 * (wt a Z * F Z ^ 2)
  exact le_of_eq (by ring)

lemma restore_mini (h : Rates a N ρ K) (hu : U ∈ six N) (m) (b : M) :
    norm2 a (mini N m U) b ≤ K^10 * norm2 a (mini N m U) (subtotal (mini N m U) b) :=
  restore_part h hu (subset_refl _) b

end Erdos749.Moment.Halo
