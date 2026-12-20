import Erdos749.ClaspAtom

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Clasp

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

lemma seven_reserve (h : Stock a 1 R δ σ) (hr : 22 ≤ R)
    (hn : n < L) (hx : X ⊆ range L) (hc : X.card ≤ 7) :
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

lemma Stage.expectation (h : Stage a N R L n e δ σ ρ K Ω τ)
    (hm : m < L) (hu : U ∈ six N) (b : M) :
    wt a e * (δ^2/2) * norm2 a (clan N m e U) (subtotal (clan N m e U) b) ≤
      Mosaic.E a R (range L) (Marked.test e * (Sextet.raw (clan N m e U) b ^ 2)) := by
  have hh : ({m} : V) ⊆ range L := singleton_subset_iff.mpr (mem_range.mpr hm)
  have he := h.inside.trans h.sub
  have hb : U ∪ e ⊆ range L := union_subset ((small_iff.mp hu).1.trans h.sub) he
  have hr := h.funds.room
  have hg := stock_mono h.funds.stock (by decide : 1 ≤ 2)
  obtain ⟨v,hv,hq⟩ := hg.patches hh (by simp) hb (by
    simp only [card_singleton];have := h.chip.small;have := (small_iff.mp hu).2
    have := card_union_le U e;omega)
  have h1 : Mosaic.E a R (range L) (bench m e (clan N m e U) b) ≤
      Mosaic.E a R (range L) (Marked.test e * (Sextet.raw (clan N m e U) b ^ 2)) := by
    rw [hq _ (bench_read m N U e L b),hq _ (raw_read m N U e L b)]
    exact hv.mono fun F _ => bench_bound m N U e F b
  apply le_trans _ h1
  rw [norm2,Finset.mul_sum,bench,map_sum]
  refine sum_le_sum fun X hX => ?_
  obtain ⟨hx,hd⟩ := free_iff.mp (clan_iff.mp hX).1
  have hc := short_iff.mp hx
  have hm' := seven_reserve hg (by omega) hm (union_subset (hc.1.trans h.sub) he)
    ((card_union_le _ _).trans (Nat.add_le_add hc.2 h.chip.small))
  rw [map_smul,smul_eq_mul,← mul_assoc,mul_comm _ (Mosaic.E a R (range L) _)]
  rw [show wt a (X ∪ e) = wt a X * wt a e from prod_union hd] at hm'
  exact mul_le_mul_of_nonneg_right ((le_of_eq (by ring)).trans hm') (sq_nonneg _)

lemma Stage.raw (h : Stage a N R L n e δ σ ρ K Ω τ)
    (hm : m < L) (hu : U ∈ six N) (b : M) :
    8*τ*wt a e*K^7*(2*K)^7 * norm2 a (clan N m e U) b ≤
      Mosaic.E a R (range L) (Marked.test e * (Sextet.raw (clan N m e U) b ^ 2)) := by
  have hk := h.funds.cap.kp
  have ht := h.funds.pos;have hw := wt_pos a e
  have hb := norm2_nn a (clan N m e U) (subtotal (clan N m e U) b)
  apply le_trans _ (h.expectation hm hu b)
  apply (mul_le_mul_of_nonneg_left (restore_part h.funds.cap.rates hu
    (clan_mini N m e U) b) (by positivity)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hb
  have hh : δ^4 ≤ δ^2 := pow_le_pow_of_le_one h.funds.stock.pos.le
    (by linarith [h.funds.stock.small]) (by decide)
  linarith only [mul_le_mul_of_nonneg_right (h.funds.budget.trans hh) hw,
    show 0 ≤ τ*wt a e*K^24 by positivity]

lemma transition (a : Coin) (hc : C ⊆ free N e) (b : M) :
    Sextet.raw C b = poly a C (change a C b) + poly a (free N e \ C) (change a C b) := by
  have hh : poly a (short N) (change a C b) = poly a (free N e) (change a C b) := by
    refine Eq.symm (sum_subset (free_sub _ _) ?_)
    intro X hx hn
    have he : above C X = ∅ := by
      apply eq_empty_of_forall_notMem
      intro Y hy
      obtain ⟨hy,hxy⟩ := above_iff.mp hy
      exact hn (free_iff.mpr ⟨hx,(free_iff.mp (hc hy)).2.mono_left hxy⟩)
    simp [change,he]
  rw [to_short a (hc.trans (free_sub _ _)),hh,add_comm]
  exact (sum_sdiff hc).symm

lemma modest {H B : ℝ} (ht : 0 < τ) (hk : 0 < K) {A : ℝ}
    (hh : 2*τ*|H| ≤ wt a e*K^7 * norm2 a C b + τ^2 * (wt a e*K^7 * norm2 a G c))
    (hb : norm2 a C b ≤ τ^2*A^7*B) (hd : norm2 a G c ≤ A^7*B) :
    H ≤ τ*wt a e*K^7*A^7*B := by
  have hw := wt_pos a e
  apply (le_abs_self _).trans
  apply le_of_mul_le_mul_left _ (show 0 < 2*τ by positivity)
  refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
      (by positivity)) (by positivity))).trans ?_)
  exact le_of_eq (by ring)

end Erdos749.Moment.Clasp
