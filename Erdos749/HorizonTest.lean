import Erdos749.HorizonBurst

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Horizon

open Mosaic Quint Localize Sextet
variable {X Y S T D P Q I U Z : V} {i j q m n k N R H L s t a₁ a₂ a₃ : ℕ}
  {a : Coin} {K δ σ c b : ℝ} {C G : Finset V}
  {B u r ε : ℝ}


def sample (a : Coin) (i q k : ℕ) :=
  wave a i q k + (energy a i q k / 2) • wick a (anchor i q)

lemma poly_one (a : Coin) (hx : X ∈ six N) : Exposure.Polynomial 6 N (wick a X) := by
  let c : M := fun Y => if Y = X then 1 else 0
  obtain ⟨b,hb⟩ := onto a (six N) c
  have he : Sextet.raw (six N) b = wick a X := by
    rw [centred a (subset_refl _), (Sextet.restrict a hb).1]
    simp [Sextet.poly,c,ite_smul,hx]
  refine ⟨b,fun F _ => ?_⟩
  rw [← he,Sextet.raw,Finset.sum_apply]
  rfl

lemma poly_sum {ι : Type} {s : Finset ι} {f : ι → M}
    (h : ∀ i ∈ s, Exposure.Polynomial 6 N (f i)) :
    Exposure.Polynomial 6 N (∑ i ∈ s, f i) := by
  unfold Exposure.Polynomial at h
  choose! w hw using h
  refine ⟨fun X => ∑ i ∈ s, w i X,fun F hF => ?_⟩
  rw [Finset.sum_apply]
  simp only [sum_mul]
  rw [sum_comm (s := (range N).powerset.filter (fun X => X.card ≤ 6))]
  exact sum_congr rfl fun i hi => hw i hi F hF

lemma sample_poly (a : Coin) (hi : i < q) (hx : anchor i q ⊆ range N)
    (hn : 41*(q*64^k) ≤ N) : Exposure.Polynomial 6 N (sample a i q k) := by
  have hw : Exposure.Polynomial 6 N (wave a i q k) :=
    poly_sum fun _ ht => poly_sum fun _ hy => poly_one a (at_scale hi (earlier hn ht) hy)
  have he : anchor i q ∈ six N := small_iff.mpr ⟨hx,by rw [anchor_two (by omega)];decide⟩
  obtain ⟨w,hw⟩ := hw
  obtain ⟨v,hv⟩ := poly_one a he
  refine ⟨fun X => w X + (energy a i q k/2) * v X,fun F hF => ?_⟩
  simp only [sample,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hw F hF,hv F hF,
    add_mul,sum_add_distrib,mul_assoc,mul_sum]

lemma anchor_bound (a : Coin) (hr : 12 ≤ R) (hi : i < q) (hx : anchor i q ⊆ range N) :
    Mosaic.E a R (range N) (wick a (anchor i q) * wick a (anchor i q)) ≤
      wt a (anchor i q) := by
  change matrix a R (range N) _ _ ≤ _
  rw [row_self a (by omega) hx (by rw [anchor_two (by omega)];decide),variance]
  apply mul_le_of_le_one_right (wt_pos a _)
  have he : i ∉ ({i+q}:V) := by simp; omega
  rw [anchor,blank,prod_insert he,prod_singleton]
  exact (mul_le_of_le_one_left (sub_nonneg.mpr (a.bound _))
    (sub_le_self _ (a.pos _))).trans (sub_le_self _ (a.pos _))

lemma sample_lt (h : Upper a B) (hr : 12 ≤ R) (hi : i < q) (hx : anchor i q ⊆ range N)
    (hn : 41*(q*64^k) ≤ N) (hw : 0 < energy a i q k)
    (he : 4*price B^7 < wt a (anchor i q) * energy a i q k) :
    Mosaic.E a R (range N) (sample a i q k ^ 2) < 0 := by
  have hc := wave_cross a hr hi hx hn
  have hs := wave_sq h hr hi hn
  have ht := anchor_bound a hr hi hx
  simp only [sample,sq,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    map_add,map_smul,smul_eq_mul]
  rw [mul_comm (wave a i q k) (wick a (anchor i q)),hc]
  linarith only [hs,mul_le_mul_of_nonneg_right ht (sq_nonneg (energy a i q k)),
    mul_lt_mul_of_pos_right he hw]

end Erdos749.Moment.Horizon
