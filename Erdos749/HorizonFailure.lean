import Erdos749.HorizonTest

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Horizon

open Mosaic Quint Localize Sextet
variable {X Y S T D P Q I U Z : V} {i j q m n k N R H L s t a₁ a₂ a₃ : ℕ}
  {a : Coin} {K δ σ c b : ℝ} {C G : Finset V}
  {B u r ε : ℝ}


/-- The projective cap-eight functional has a negative square on this horizon. -/
def Negative (a : Coin) (R N : ℕ) :=
  ∃ P : M, Exposure.Polynomial 6 N P ∧ Mosaic.E a R (range N) (P^2) < 0

def factor (B : ℝ) := 4*164^3*price B^7

lemma factor_pos (hb : 0 ≤ B) : 0 < factor B := by unfold factor price;positivity

variable {z : Prism.Tile δ ε}

/-- Finite witness: k geometrically separated families are mutually orthogonal
but each has a substantial correlation with the very same small anchor. -/
theorem failure (h : Prism.Pattern u r z a) (hu : 1 ≤ u) (he : ε ≤ 1/2)
    (hb : Upper a B) (hr : 12 ≤ R) (hk : factor B*z.U < k)
    (hn : 41*(z.L*64^k) ≤ N) : Negative a R N := by
  obtain ⟨i,hi,hw,hm⟩ := abundant h hu he
  have hx : anchor i z.L ⊆ range N := by
    have hh : z.L ≤ z.L*64^k := Nat.le_mul_of_pos_right _ (by positivity)
    intro j hj
    simp only [anchor,mem_insert,mem_singleton] at hj
    exact mem_range.mpr (by omega)
  have he' : (k:ℝ)*(1/164:ℝ)^3 ≤ energy a i z.L k := by
    have hh := sum_le_sum (s := range k) (fun t _ => hm (64^t) (by positivity))
    rwa [sum_const,card_range,nsmul_eq_mul] at hh
  have hp := factor_pos hb.pos
  have hz : (0:ℝ) < z.U := by exact_mod_cast z.Upos
  have hk' : (0:ℝ) < k := lt_trans (by positivity) hk
  have hh : 0 < energy a i z.L k := lt_of_lt_of_le (by positivity) he'
  refine ⟨sample a i z.L k,sample_poly a hi hx hn,sample_lt hb hr hi hx hn hh ?_⟩
  rw [hw,div_mul_eq_mul_div,lt_div_iff₀ hz]
  apply lt_of_lt_of_le _ (le_mul_of_one_le_left hh.le hu)
  apply lt_of_lt_of_le _ he'
  unfold factor at hk
  linarith only [hk]

lemma tile_width (z : Prism.Tile δ ε) (he : ε ≤ 1/2) : (z.U:ℝ) ≤ 2*z.L := by
  have hl := z.Lpos
  have hu := z.Upos
  have hh := lt_of_le_of_lt (by linarith : 1/2 ≤ 1-ε) z.mass
  rw [lt_div_iff₀ (by positivity)] at hh
  have hs : (z.S.card:ℝ) ≤ z.L := by exact_mod_cast card_le_card z.size |>.trans (card_range _).le
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < z.L by positivity)
  linarith only [hh,pow_le_pow_left₀ (by positivity) hs 2]

def horizon (B : ℝ) := 110+128*factor B

lemma horizon_pos (hb : 0 ≤ B) : 0 < horizon B := by
  have := factor_pos hb
  unfold horizon;positivity

lemma enough (hb : 0 ≤ B) (z : Prism.Tile δ ε) (he : ε ≤ 1/2)
    (hn : horizon B*z.L < Sextet.span N) :
    ∃ k : ℕ, factor B*z.U < k ∧ 41*(z.L*64^k) ≤ N := by
  let k := ⌊factor B*z.U⌋₊+1
  have hk : factor B*z.U < k := by simpa [k] using Nat.lt_floor_add_one (factor B*z.U)
  refine ⟨k,hk,?_⟩
  by_contra! hh
  have hl : 1 ≤ (z.L:ℝ) := by exact_mod_cast z.Lpos
  have hp : (0:ℝ) < z.L := by linarith
  have hf := factor_pos hb
  have hk' : (k:ℝ) ≤ factor B*z.U+1 := by
    rw [show (k:ℝ)=↑⌊factor B*z.U⌋₊+1 by simp [k]]
    gcongr; exact Nat.floor_le (by positivity)
  have he' : (N:ℝ)+1 ≤ (41*z.L)*(64:ℝ)^k := by
    rw [mul_assoc];exact_mod_cast hh
  have hu := Real.log_le_log (by positivity) he'
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at hu
  unfold horizon Sextet.span at hn
  linarith only [hn,hl,hu,Real.log_le_sub_one_of_pos (by positivity : 0 < (41:ℝ)*z.L),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<64))
      (Nat.cast_nonneg (α := ℝ) k),
    mul_le_mul_of_nonneg_left (tile_width z he) hf.le, hk', mul_pos hf hp]

theorem beyond (h : Prism.Pattern u r z a) (hu : 1 ≤ u) (he : ε ≤ 1/2)
    (hb : Upper a B) (hr : 12 ≤ R) (hn : horizon B*z.L < Sextet.span N) :
    Negative a R N := by
  obtain ⟨k,hk,hn'⟩ := enough hb.pos z he hn
  exact failure h hu he hb hr hk hn'

theorem eventually_negative (h : Prism.Pattern u r z a) (hu : 1 ≤ u) (he : ε ≤ 1/2)
    (hr : 12 ≤ R) : ∀ᶠ N in atTop, Negative a R N := by
  obtain ⟨k,hk⟩ := exists_nat_gt (factor (r^2*z.L)*z.U)
  exact (eventually_ge_atTop (41*(z.L*64^k))).mono fun _ hn =>
    failure h hu he (pattern h) hr hk hn

/-- The thickened-tile family used by the low-hole construction cannot
stay positive past an exponential in its onset, with a constant depending
only on the base tile. -/
theorem thick (h : Prism.Pattern u r z a) (hu : 1 ≤ u) (hu' : u ≤ 2)
    (he : ε ≤ 1/2) (hr : 12 ≤ R) (hl : z.L = m^2*L) (hm : m^2 ≤ z.U)
    (hn : (m:ℝ)^2*L^2 ≤ N) (hh : horizon (4*L)*N < Sextet.span H) :
    Negative a R H := by
  have hp : (0:ℝ) < z.U := by exact_mod_cast z.Upos
  have hl' : (z.L:ℝ) = (m:ℝ)^2*L := by exact_mod_cast hl
  have hm' : (m:ℝ)^2 ≤ z.U := by exact_mod_cast hm
  have hb : r^2*z.L ≤ 4*L := by
    rw [h.scale,hl',div_mul_eq_mul_div,div_le_iff₀ hp]
    calc
      _ ≤ 2*2*((z.U:ℝ)*L) := by gcongr
      _ = _ := by ring
  have hx : Upper a (4*L) := fun j => (pattern h j).trans hb
  apply beyond h hu he hx hr
  apply lt_of_le_of_lt _ hh
  apply mul_le_mul_of_nonneg_left _ (horizon_pos hx.pos).le
  rw [hl']
  exact le_trans (mul_le_mul_of_nonneg_left
    (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) L : (L:ℝ) ≤ L^2) (sq_nonneg _)) hn

end Erdos749.Moment.Horizon
