import Erdos749.CrownEver

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


open Prism
variable {η : ℝ}

set_option exponentiation.threshold 400 in
/-- The onset depends on s,d and the tolerance, never on a terminal
horizon. The signed functional and all of its repairs are fixed once
these parameters have been chosen. -/
theorem supply_for (hη : 0 < η) (f : ℝ → ℝ) (hf : ∀ δ, 0 < δ → 0 < f δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s R : ℕ, 1 ≤ s → 22 ≤ R →
      ∃ (δ σ τ ρ : ℝ) (a : Coin), Overlay a s R δ σ τ ∧
        16*τ*(2*Zenith.base)^24 ≤ f δ ∧
        (∀ H : ℕ, Reserve a H R δ σ ρ Zenith.base ((2*H+1:ℕ)+1:ℝ) τ) ∧
        ∀ N : ℕ, C*B^s*(R+1:ℝ)^2 ≤ N → ∑ n ∈ range N, Shield.slack a δ n < η*N := by
  let δ := min (1/512) (η/200)
  let u := 64^5/δ^2
  have hd : 0 < δ := by unfold δ;positivity
  have hd' : δ ≤ 1/512 := min_le_left _ _
  let x := min δ (f δ)
  have hx : 0 < x := lt_min hd (hf _ hd)
  have hx' : x ≤ δ := min_le_left _ _
  have hx2 : x^2 ≤ δ^2 := pow_le_pow_left₀ hx.le hx' _
  obtain ⟨τ,ρ,ht,ht',he,hε,htb,hb⟩ := investor hx (hx'.trans hd')
  have hf' : 16*τ*(2*Zenith.base)^24 ≤ f δ :=
    htb.trans ((pow_le_of_le_one hx.le (by linarith) (by decide : 2 ≠ 0)).trans
      (min_le_right _ _))
  have hu : 1 < u := (one_lt_div (by positivity : 0 < δ^2)).mpr (by nlinarith)
  obtain ⟨z,_⟩ := tiles (by positivity : 0 < ρ/2) (by positivity : 0 < δ^2) 1
  let v := 6 + 16*(z.L:ℝ)/ρ + 2^320/τ
  have hv : 6 ≤ v := by
    unfold v
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have hv' : 0 < v := by linarith
  have hL : 1 ≤ (z.L:ℝ) := by exact_mod_cast z.Lpos
  have hL' : 0 < (z.L:ℝ) := by linarith
  refine ⟨(2*(2*v)*z.L/δ)^2,by positivity,u^2,by nlinarith,fun s R h1 hR => ?_⟩
  obtain ⟨M,hM,hm,hM'⟩ := Mosaic.choose hu hv s R
  have hm' : 0 < (M:ℝ) := hv'.trans hM
  have hf : 16*(z.L:ℝ)/ρ < ((2*M:ℕ):ℝ) := by
    push_cast
    have := show 0 < (2:ℝ)^320/τ by positivity
    unfold v at hM;linarith
  obtain ⟨a,t,r,ha,hT,hl,hh,hp⟩ := Quint.supply_tile hd hd' he (hε.trans hx2) z (2*M) hf
  have htau : 2^320/τ ≤ M := (le_add_of_nonneg_left (by positivity)).trans hM.le
  have hg := grow_overlay ha hm' hm ht htau hp
  have hs : 2/((2*M:ℕ):ℝ) ≤ ρ := by
    rw [div_le_iff₀ (by push_cast;positivity)]
    linarith only [(div_lt_iff₀ he).mp hf,hL]
  refine ⟨δ,_,τ,ρ,a,hg,hf',forever ha (stock_mono hg.toStock h1) hR hs ht ht' (htb.trans hx2) hb,
    fun N hN => ?_⟩
  have hu' : 0 < u := by linarith
  have hN' : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hN
  have hw : ((2*M:ℕ):ℝ) ≤ 2*(2*v)*u^s*(R+1:ℝ) := by push_cast;linarith only [hM']
  exact (Mosaic.invoice ha.toFits hT hl hh (scale_onset hd hw hN)).trans_lt
    (mul_lt_mul_of_pos_right (by linarith only [hη,show δ ≤ η/200 from min_le_right _ _]) hN')

theorem supply (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s R : ℕ, 1 ≤ s → 22 ≤ R →
      ∃ (δ σ τ ρ : ℝ) (a : Coin), Overlay a s R δ σ τ ∧
        (∀ H : ℕ, Reserve a H R δ σ ρ Zenith.base ((2*H+1:ℕ)+1:ℝ) τ) ∧
        ∀ N : ℕ, C*B^s*(R+1:ℝ)^2 ≤ N → ∑ n ∈ range N, Shield.slack a δ n < η*N := by
  obtain ⟨C,hC,B,hB,h⟩ := supply_for hη (fun _ => 1) (fun _ _ => zero_lt_one)
  refine ⟨C,hC,B,hB,fun s R h1 hR => ?_⟩
  obtain ⟨δ,σ,τ,ρ,a,ha,_,hp,he⟩ := h s R h1 hR
  exact ⟨δ,σ,τ,ρ,a,ha,hp,he⟩

end Erdos749.Moment.Crown
