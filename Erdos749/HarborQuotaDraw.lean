import Erdos749.HarborQuota

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators Pointwise
open Function
variable {n l m x y t : ℕ} {S T : Finset (Word n)}
variable {k C Q v : ℕ} {a b B η : ℝ}

def localMiss (Q C k : ℕ) : ℝ := 4*C*(Q:ℝ)^2/k^2

structure Cheap (B : ℝ) (C k n : ℕ) : Prop where
  start : 100000000 ≤ n
  many : 0 < k
  fits : 34*k ≤ 2^(n/5000)
  first : 68*B*(k:ℝ)^2 ≤ √(n:ℝ)
  second : 4*C*(k:ℝ)^2 ≤ √(n:ℝ)

structure Purchase (D : Finset (Word n)) (Q C k : ℕ) (b : ℝ) (T : Finset (Word n)) :
    Prop where
  size : T.card ≤ 2*k*2^n
  lost : (Harbor.lost T : ℝ) ≤ localMiss Q C k * 4^n
  charge : ∀ z, ((mixed T T z + mixed T D z : ℕ) : ℝ) ≤ (4+40*b)*tempo n

theorem buy (stock : Stock Q C b B) (h : Cheap B C k n)
    (hS : (S.card : ℝ) ≤ 34*(k:ℝ)*2^n) :
    ∃ T, Purchase S Q C k b T := by
  obtain ⟨Ω,fi,ne,f,v,hv,hv',hs,hc,hl⟩ :=
    stock.supply n h.start _ _ (fits hS h.fits)
  have hn : (1:ℝ) < n := by exact_mod_cast (show 1 < n from by have := h.start; omega)
  have hk := h.many
  have hq := stock.qpos
  have hp := stock.cpos
  have hm : 0 < localMiss Q C k := by unfold localMiss; positivity
  obtain ⟨hm',ht⟩ := sufficient hv' hk hq hm
    (by rw [localMiss, div_mul_cancel₀ _ (by positivity)])
  have hcov := tile_coverage hs hc hm' hm ht
  have hb := stock.Bpos
  have hd := demand_pos n S
  have ha : 2*k*(B*demand n S) ≤ √(n:ℝ) := by
    refine le_trans ?_ h.first
    have hc' := mul_le_mul_of_nonneg_left (demand_bound hk hS)
      (by positivity : 0 ≤ 2*k*B)
    linarith
  have hu := lottery_safe (Ω := Draw Ω (Word n) k)
    (X := fun z w => (mixed (tile f w) S z : ℝ)) hn stock.bpos (by positivity) ha
    (tile_light stock.bpos (hl S (Or.inl (mem_singleton_self _))))
  obtain ⟨w,hw,hw'⟩ := (hcov.both hu).choose (by norm_num)
  refine ⟨tile f w, (tile_size hs w).trans (Nat.mul_le_mul_left _ hv), ?_, ?_⟩
  · rw [word_card, Nat.cast_pow, Nat.cast_ofNat] at hw
    exact hw
  · intro z
    have H := Nat.cast_le (α := ℝ) |>.mpr (tile_cap hc w z)
    push_cast at H ⊢
    linarith [hw' z, h.second, sqrt_bill hn]

end Erdos749.Harbor
