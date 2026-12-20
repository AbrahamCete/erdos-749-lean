import Erdos749.SpliceScan

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Splice
open Trellis Harbor

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

variable {D : Lane n} {P : Packet D k} {S : Bands D} {α : Tags k}
variable {Ω Γ I : Type} [Fintype Ω] {b₀ u₀ : ℝ} {f : Ω → Finset (Word D.width)}
variable {B : ℝ} {L : ℕ} {W : Finset (Word D.width)}

lemma light_larger {X : Ω → ℝ} (hb : 0 < b₀) (hB : b₀ ≤ B) (hu : 0 ≤ u₀)
    (h : Light X b₀ u₀) : Light X B u₀ := by
  intro t ht
  have hp := hb.trans_le hB
  have he (w : Ω) : t*X w/B = t*b₀/B*X w/b₀ := by field_simp
  simp_rw [he]
  apply (h _ (by positivity)).trans
  apply exp_le_exp.mpr
  rw [div_le_div_iff₀ hb hp]
  have hw := (le_div_iff₀ hp).mp
    (show exp (t*b₀/B)-1 ≤ (exp t-1)*b₀/B from sub_le_iff_le_add.mpr
      (chord hp hb.le hB t))
  linarith [mul_le_mul_of_nonneg_right hw hu]

theorem supply : ∃ (Q C : ℕ) (b₀ B : ℝ), 1 ≤ b₀ ∧ Stock Q C b₀ B := by
  obtain ⟨Q,C,b,B,h⟩ := Trellis.supply
  have hp := h.Bpos
  refine ⟨Q,C,max 1 b,B,le_max_left ..,h.qpos,h.cpos,h.bpos.trans_le (le_max_right ..),
    hp,?_⟩
  intro m hm A T hs
  obtain ⟨Ω,fi,ne,f,v,hv,he,hf,hc,hl⟩ := h.supply m hm A T hs
  refine ⟨Ω,fi,ne,f,v,hv,he,hf,hc,?_⟩
  intro W hw t
  exact light_larger h.bpos (le_max_right ..) (mul_nonneg hp.le (demand_pos _ _).le)
    (hl W hw _)

lemma scan_low (hd : Scale D k B) (hB : 0 < B) (hc : 64*B ≤ (2:ℝ)^D.bump)
    (hw : W.card ≤ 2^(D.width-D.a/2)) {t : ℝ}
    (ht : t ≤ ((D.a/2:ℕ):ℝ)/4) :
    exp t * (64*k*(B*demand D.width W)) ≤ 1 := by
  have hh : 5000*(D.a/2) ≤ D.width := by have := hd.narrow; omega
  have hs := sparse_demand hh hw
  have hf : (k:ℝ) ≤ 2^D.bump := by exact_mod_cast hd.few
  have hh' := mul_le_mul hf hc (by positivity) (by positivity)
  have he := exp_low (D.a/2) (D.bump+D.bump) (by unfold Lane.bump; omega)
  rw [pow_add] at he
  have hu := mul_le_mul (exp_le_exp.mpr ht) hh' (by positivity) (exp_pos _).le
  have hv := mul_le_mul hu hs (demand_pos _ _).le (by positivity)
  have hy := (mul_le_mul_of_nonneg_right he
    (by positivity : 0 ≤ 1/(2:ℝ)^(D.a/2))).trans_eq (mul_one_div_cancel (by positivity))
  linarith

lemma stress_bound (hd : Scale D k B) (hB : 0 < B) (hc : 64*B ≤ (2:ℝ)^D.bump)
    (hb : 1 ≤ b₀) {Y : Finset (Word (n-b))}
    (hw : (probe D b Y).card ≤ 2^(D.width-D.a/2))
    (h : ∀ t, Light (fun i => (mixed (probe D b Y) (f i) t : ℝ)) b₀
      (B*demand D.width (probe D b Y)))
    {t : ℝ} (ht : t ≤ ((D.a/2:ℕ):ℝ)/4) (hp : 0 ≤ t) (U V : ℕ) :
    (𝔼 w : Dice Ω n k, exp (t * (scan (print D f w) b Y U V).card / (32*b₀))) ≤ 3 := by
  have hl := scan_light (k := k) (by linarith : 0 < b₀) h U V
  apply (hl t hp).trans
  refine le_trans (b := exp 1) (exp_le_exp.mpr ((div_le_iff₀ (by linarith)).mpr ?_))
    (by linarith [exp_one_lt_d9])
  have hd' := demand_pos D.width (probe D b Y)
  linarith [scan_low hd hB hc hw ht,
    (show 0 ≤ 64*k*(B*demand D.width (probe D b Y)) by positivity)]

end Erdos749.Splice
