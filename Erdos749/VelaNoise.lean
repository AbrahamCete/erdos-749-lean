import Erdos749.VelaLift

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

lemma weight_small (hw : ∀ i, w.p i ≤ σ) (hs : σ ≤ 1) (hx : X.Nonempty) :
    weight w X ≤ σ := by
  obtain ⟨i,hi⟩ := hx
  unfold weight
  rw [← mul_prod_erase _ _ hi]
  exact (mul_le_of_le_one_right (w.nn i)
    (prod_le_one₀ (fun _ _ => w.nn _) fun j _ => (hw j).trans hs)).trans (hw i)

lemma Band.factor_bound (h : Band μ β) (k) : 0 ≤ factor μ β k ∧ factor μ β k ≤ 4 := by
  have hh := h.low
  unfold factor
  split <;> constructor <;> linarith only [hh,h.pos,h.le,h.top]

lemma Band.seq_bound (h : Band μ β) (hk : k ≤ 4) : 0 ≤ seq μ β k ∧ seq μ β k ≤ 64 := by
  have hu : 0 ≤ μ := by linarith [h.low]
  have hw : μ^k ≤ 16 := (pow_le_pow_left₀ hu h.top k).trans
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk).trans (by norm_num))
  exact ⟨mul_nonneg (pow_nonneg hu _) (h.factor_bound _).1,
    (mul_le_mul hw (h.factor_bound k).2 (h.factor_bound k).1 (by norm_num)).trans (by norm_num)⟩

lemma noise (h : Band μ β) (hw : ∀ i, w.p i ≤ σ) (hp : 0 ≤ σ) (hs : σ ≤ 1)
    (hx : X ⊆ w.S) (hy : Y ⊆ w.S) (h1 : X.card ≤ 2) (h2 : Y.card ≤ 2) :
    |Trace.blend (seq μ β) w (feature X) (feature Y) -
        weight w (X ∪ Y) * seq μ β (X ∪ Y).card| ≤ 192*σ*weight w (X ∪ Y) := by
  have hu := card_union_add_card_inter X Y
  have hi := (card_le_card (inter_subset_left : X ∩ Y ⊆ X)).trans h1
  have hx' := h.seq_bound (show X.card + Y.card ≤ 4 by omega)
  have hy' := h.seq_bound (show X.card + Y.card - 1 ≤ 4 by omega)
  have hP := weight_nonneg w (X ∪ Y)
  rw [Trace.blend_eq,bass _ hx hy h1 h2,middle _ hx hy h1 h2,highest _ hx h1 h2,
    ← mul_add,← mul_add,← mul_sub,abs_mul,abs_of_nonneg hP,mul_comm (192*σ)]
  apply mul_le_mul_of_nonneg_left _ hP
  rcases (X ∩ Y).eq_empty_or_nonempty with h0|hne
  · have hh : (X ∪ Y).card = X.card + Y.card := by simp [h0] at hu;assumption
    simp [h0,hh,weight,hp]
  have hz : (X ∩ Y).card > 0 := card_pos.mpr hne
  have hI := weight_small hw hs hne
  have hle := mul_le_mul hx'.2 hI (weight_nonneg w _) (by norm_num)
  have hge := mul_nonneg hx'.1 (weight_nonneg w (X ∩ Y))
  rcases Nat.lt_or_eq_of_le hi with hv|hv
  · have hc : (X ∩ Y).card = 1 := by omega
    obtain ⟨i,he⟩ := card_eq_one.mp hc
    have hh : (X ∪ Y).card = X.card + Y.card - 1 := by omega
    have hg : ∑ j ∈ X ∩ Y, weight w ((X ∩ Y).erase j) = 1 := by simp [he,weight]
    rw [hg,ite_eq_right (by omega),hh]
    exact abs_le.mpr (by constructor <;> linarith only [hge,hle,hp])
  have hg : (X ∪ Y).card = 2 := by
    have hh := card_le_card (inter_subset_right : X ∩ Y ⊆ Y)
    have hh' := card_le_card (inter_subset_left : X ∩ Y ⊆ X)
    omega
  have he : (∑ i ∈ X ∩ Y, weight w ((X ∩ Y).erase i)) ≤ 2*σ := by
    calc
      _ ≤ ∑ _i ∈ X ∩ Y, σ := by
        apply sum_le_sum;intro i hi
        exact weight_small hw hs (card_pos.mp (by rw [card_erase_of_mem hi,hv];decide))
      _ = _ := by simp [hv]
  have h0 := sum_nonneg (s:=X ∩ Y) (f:=fun i => weight w ((X ∩ Y).erase i))
    (fun _ _ => weight_nonneg _ _)
  rw [ite_eq_left hv,hg]
  have h4 := mul_le_mul hy'.2 he h0 (by norm_num)
  exact abs_le.mpr (by constructor <;> linarith only [hge,hle,hp,mul_nonneg hy'.1 h0,h4])

end Erdos749.Moment.Vela
