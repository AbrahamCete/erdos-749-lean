import Erdos749.CrownClass

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


def face (N n : ℕ) (U X : V) := X.card = 6 → X ∈ block N n U

lemma face_row (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hu : U ∈ six N) (hx : X ∈ six N) (hc : C ⊆ six N) (hf : ∀ Y ∈ C, face N n U Y) :
    ∑ Y ∈ C, |matrix a R S X Y| ≤ (2*K)^7*wt a X := by
  let G := C.filter (Hook X)
  have he : G ⊆ above (block N n U) ∅ := by
    intro Y hy
    obtain ⟨hy,hg⟩ := mem_filter.mp hy
    exact above_iff.mpr ⟨hf _ hy hg.six,empty_subset _⟩
  have hh : ∑ Y ∈ G, |matrix a R S X Y| ≤ wt a X * (2*K)^6 := by
    have hz : (∅ : V) ∈ six N := small_iff.mpr (by simp)
    have hw : ∑ Y ∈ G, wt a Y ≤ (2*K)^6 := by
      apply (sum_le_sum_of_subset_of_nonneg he (fun _ _ _ => wt_pos a _)).trans
      simpa [wt] using h.rates.all_weight hu hz n
    apply le_trans _ (mul_le_mul_of_nonneg_left hw (wt_pos a X))
    rw [mul_sum]
    refine sum_le_sum fun Y hy => ?_
    obtain ⟨hy,hg⟩ := mem_filter.mp hy
    have hy' := (small_iff.mp (hc hy)).1
    have hnn := mul_nonneg (wt_pos a X) (wt_pos a Y)
    rw [hg.entry a hr ((small_iff.mp hx).1.trans hs) (hy'.trans hs),abs_div,abs_neg,
      abs_of_nonneg hnn,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [hnn]
  have hv := unhooked h hr hs hx (C := C.filter fun Y => ¬Hook X Y)
    ((filter_subset _ _).trans hc) (fun _ hy => (mem_filter.mp hy).2)
  rw [← sum_filter_add_sum_filter_not C (Hook X)]
  refine (add_le_add hh hv).trans ?_
  have hk := h.kp
  have hw := wt_pos a X
  have hg := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by linarith [h.large] : 1 ≤ K) (by decide : 6 ≤ 7)) hw
  linarith only [hg,show 0 ≤ wt a X*K^7 by positivity]

lemma face_modulus (h : Capacity a N σ ρ K Ω) (hr : 12 ≤ R) (hs : range N ⊆ S)
    (hu : U ∈ six N) (hc : C ⊆ six N) (hg : G ⊆ six N)
    (hf : ∀ X ∈ C, face N n U X) (hh : ∀ Y ∈ G, face N n U Y) (b c : M)
    (ht : 0 ≤ τ) :
    2*τ*|Mosaic.E a R S (poly a C b * poly a G c)| ≤
      (2*K)^7 * norm2 a C b + τ^2 * ((2*K)^7 * norm2 a G c) := by
  have he := two_rows (fun X Y => abs_nonneg (matrix a R S X Y))
    (fun X hx => face_row h hr hs hu (hc hx) hg hh)
    (fun Y hy => by
      simpa only [symmetric a R S Y] using face_row h hr hs hu (hg hy) hc hf) b c τ
  rw [gram_eq]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) he
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun X _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Y _ => ?_)
  rw [abs_mul]

lemma prune (a : Coin) (C : Finset V) (n) (U) (b : M) :
    poly a C (change a (block N n U) b) =
      poly a (C.filter (face N n U)) (change a (block N n U) b) ∧
    norm2 a C (change a (block N n U) b) =
      norm2 a (C.filter (face N n U)) (change a (block N n U) b) := by
  have he (X) (hx : X ∈ C) (h : X ∉ C.filter (face N n U)) :
      change a (block N n U) b X = 0 := by
    unfold change
    apply sum_eq_zero
    intro Y hy
    obtain ⟨hy,hs⟩ := above_iff.mp hy
    exact (h (mem_filter.mpr ⟨hx,fun hh => by
      have := (small_iff.mp (block_iff.mp hy).1).2
      rwa [eq_of_subset_of_card_le hs (by omega)]⟩)).elim
  constructor
  · exact (sum_subset (filter_subset _ _) fun X hx h => by rw [he X hx h,zero_smul]).symm
  exact (sum_subset (filter_subset _ _) fun X hx h => by rw [he X hx h,zero_pow (by decide :
    2 ≠ 0),mul_zero]).symm

end Erdos749.Moment.Crown
