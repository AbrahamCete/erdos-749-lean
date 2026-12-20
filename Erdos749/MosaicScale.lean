import Erdos749.MosaicInvoice

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-! The starting scale is quadratic in the vertex budget R,
and only singly exponential in the number of tested targets s. -/

open Prism
variable {a : Coin} {δ σ η r b u v : ℝ} {M L N s R : ℕ}

lemma choose (hu : 1 < u) (hv : 6 ≤ v) (s R : ℕ) :
    ∃ M : ℕ, v < (M:ℝ) ∧ 6*u^s*(R+1:ℝ) ≤ M ∧ (M:ℝ) ≤ 2*v*u^s*(R+1:ℝ) := by
  let z := v*u^s*(R+1:ℝ)
  have he : v ≤ z := le_mul_of_one_le_right (by linarith : 0 ≤ v)
    (show (1:ℝ) ≤ u^s*(R+1:ℝ) from one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hu.le) (by simp)) |>.trans_eq (mul_assoc _ _ _).symm
  have hh : 0 ≤ z := by linarith
  refine ⟨⌊z⌋₊+1,?_,?_,?_⟩ <;> rw [Nat.cast_add,Nat.cast_one]
  · exact he.trans_lt (Nat.lt_floor_add_one _)
  · apply le_trans _ (Nat.lt_floor_add_one z).le
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hv (pow_nonneg (by linarith : 0 ≤ u) _)) (by positivity)
  have hf := Nat.floor_le hh
  rw [show 2*v*u^s*(R+1:ℝ) = 2*z by unfold z;ring]
  linarith

lemma scale_room (hd : 0 < δ) (hm : 0 < (M:ℝ))
    (hM : 6*(64^5/δ^2)^s*(R+1:ℝ) ≤ M) :
    3*amt R (2/M) (5*s) ≤ (δ^2)^s := by
  rw [div_pow,← pow_mul,← mul_div_assoc,div_mul_eq_mul_div,
    div_le_iff₀ (by positivity)] at hM
  unfold amt loss
  rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hm]
  linarith only [hM]

lemma scale_onset (hd : 0 < δ) (hM : (M:ℝ) ≤ 2*v*u^s*(R+1:ℝ))
    (hN : (2*v*L/δ)^2*(u^2)^s*(R+1:ℝ)^2 ≤ N) :
    (M:ℝ)^2*L^2 ≤ δ^2*N := by
  have hn := mul_le_mul_of_nonneg_left hN (sq_nonneg δ)
  rw [div_pow,← pow_mul,mul_comm 2 s,pow_mul] at hn
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hM 2)
    (sq_nonneg (L:ℝ))).trans
  apply le_trans _ hn
  field_simp
  exact le_of_eq (by ring)

theorem supply (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s R : ℕ,
      ∃ (δ σ : ℝ) (a : Coin), Stock a s R δ σ ∧
        ∀ N : ℕ, C*B^s*(R+1:ℝ)^2 ≤ N → ∑ n ∈ range N, Shield.slack a δ n < η*N := by
  let δ := min (1/512) (η/200)
  let ε := δ^2/10000000000000000
  let u := 64^5/δ^2
  have hd : 0 < δ := by unfold δ;positivity
  have hd' : δ ≤ 1/512 := min_le_left _ _
  have he : 0 < ε := by unfold ε;positivity
  have hu : 1 < u := (one_lt_div (by positivity : 0 < δ^2)).mpr (by nlinarith)
  obtain ⟨z,_⟩ := tiles (by positivity : 0 < ε/2) (by positivity : 0 < δ^2) 1
  let v := 6 + 16*(z.L:ℝ)/ε
  have hv : 6 ≤ v := le_add_of_nonneg_right (by positivity)
  have hv' : 0 < v := by linarith
  have hL : 0 < (z.L:ℝ) := by exact_mod_cast z.Lpos
  refine ⟨(2*v*z.L/δ)^2,by positivity,u^2,by nlinarith,fun s R => ?_⟩
  obtain ⟨M,hM,hm,hM'⟩ := choose hu hv s R
  have hm' : 0 < (M:ℝ) := hv'.trans hM
  have hf : 16*(z.L:ℝ)/ε < M := lt_trans (by unfold v;linarith) hM
  obtain ⟨a,t,r,ha,ht,hl,hh,hp⟩ :=
    Quint.supply_tile hd hd' he (by unfold ε;linarith) z M hf
  refine ⟨δ,2/M,a,⟨⟨ha,by positivity,hp⟩,scale_room hd hm' hm⟩,fun N hN => ?_⟩
  have hu' : 0 < u := by linarith
  have hN' : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  exact (invoice ha.toFits ht hl hh (scale_onset hd hM' hN)).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [hη,show δ ≤ η/200 from min_le_right _ _]) hN')

end Erdos749.Moment.Mosaic
