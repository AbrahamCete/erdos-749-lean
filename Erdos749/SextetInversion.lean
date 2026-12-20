import Erdos749.SextetTransform

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {b c : M} {τ : ℝ}

def subtotal (C : Finset V) (b : M) : M := fun X => ∑ Z ∈ below C X, b Z

lemma cauchy64 (hc : C.card ≤ 64) (hu : 0 ≤ τ) (h : ∀ X ∈ C, b X^2 ≤ τ) :
    (∑ X ∈ C, b X)^2 ≤ 4096*τ := by
  have hh := sum_mul_sq_le_sq_mul_sq C (fun _ => (1:ℝ)) b
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hh
  have hn : (C.card : ℝ) ≤ 64 := by exact_mod_cast hc
  apply hh.trans
  have hz := sum_le_card_nsmul _ _ _ h
  rw [nsmul_eq_mul] at hz
  have hm := hz.trans (mul_le_mul_of_nonneg_right hn hu)
  exact (mul_le_mul hn hm (sum_nonneg fun X _ => sq_nonneg _) (by norm_num)).trans
    (by linarith)

lemma subtotal_price (hc : C ⊆ six N) (b : M) (hx : X ∈ C) (hk : X.card < k) :
    b X ^ 2 ≤ 10000^k * ∑ Z ∈ below C X, subtotal C b Z ^ 2 := by
  induction k generalizing X with
  | zero => omega
  | succ k ih =>
    let D := below C X
    let A := ∑ Z ∈ D, subtotal C b Z ^ 2
    have ha : 0 ≤ A := sum_nonneg fun Z _ => sq_nonneg _
    have hs : X ∈ D := below_iff.mpr ⟨hx,subset_refl _⟩
    have he : subtotal C b X^2 ≤ A := single_le_sum (f := fun Z => subtotal C b Z ^ 2)
      (fun Z _ => sq_nonneg _) hs
    have h1 (Y) (hy : Y ∈ D.erase X) : b Y^2 ≤ 10000^k * A := by
      obtain ⟨hn,hy⟩ := mem_erase.mp hy
      obtain ⟨hY,hs'⟩ := below_iff.mp hy
      have hh := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hs',hn⟩)
      apply (ih hY (by omega)).trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => sq_nonneg _)
      intro Z hZ
      obtain ⟨hZ,hz⟩ := below_iff.mp hZ
      exact below_iff.mpr ⟨hZ,hz.trans hs'⟩
    have hd : (D.erase X).card ≤ 64 := card_erase_le.trans (below_card (hc hx) C)
    have h2 := cauchy64 hd (by positivity) h1
    have h3 : (∑ Y ∈ D.erase X, b Y) = subtotal C b X - b X :=
      eq_sub_of_add_eq (sum_erase_add _ _ hs)
    rw [h3] at h2
    have h4 : A ≤ 10000^k*A :=
      le_mul_of_one_le_left ha (one_le_pow₀ (by norm_num))
    change _ ≤ (10000:ℝ)^(k+1) * A
    rw [pow_succ (10000:ℝ) k]
    linarith [sq_nonneg (2*subtotal C b X-b X)]

theorem Rates.restore (h : Rates a N σ K) (hu : U ∈ six N) (n) (b : M) :
    norm2 a (block N n U) b ≤ K^10 * norm2 a (block N n U) (subtotal (block N n U) b) := by
  let G := block N n U
  let F := subtotal G b
  have h1 (X) (hx : X ∈ G) :
      wt a X * b X ^ 2 ≤ ∑ Z ∈ below G X, K^4 * wt a X * F Z ^ 2 := by
    have hh := (small_iff.mp (block_small N n U hx)).2
    have h0 := subtotal_price (block_small N n U) b hx (show X.card < 7 by omega)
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
  rw [← Finset.sum_mul,← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.all_weight hu (block_small N n U hZ) n) (by positivity : 0 ≤ K^4))
    (sq_nonneg (F Z))).trans
  change _ ≤ K^10 * (wt a Z * F Z ^ 2)
  exact le_of_eq (by ring)

theorem Size.restore (h : Size a N σ K) (hu : U ∈ six N) (n) (b : M) :
    norm2 a (block N n U) b ≤ K^10 * norm2 a (block N n U) (subtotal (block N n U) b) :=
  h.rates.restore hu n b

end Erdos749.Moment.Sextet
