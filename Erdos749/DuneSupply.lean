import Erdos749.DuneDecor

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Dune
open Trellis Trident
open Beacon (wing wing_sub wings wing_size slice slice_sub slice_size code_size code_ship
  garage mass_bound factor Mark pencil)
open Function
open Packets.Lift (Slopes)


variable {a b c d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

set_option exponentiation.threshold 11000

variable {b B : ℝ}

/-- The whole family covers by every pair of seeds, without exceptions.
The input menu need only use the ordinary list of Trellis. -/
structure Source (C J : ℕ) (b B : ℝ) : Prop where
  cpos : 0 < C
  jpos : 0 < J
  bpos : 0 < b
  Bpos : 0 < B
  supply : ∀ m N : ℕ, ∀ [NeZero N], 100000000 ≤ m → 4^m ≤ N → N ≤ 4^(m+1) → ∀ A : Finset (Finset (ZMod N)), Sized m A ∅ →
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (f : Ω → Finset (ZMod N))
      (g : Bool → Ω → Finset (ZMod N)),
      Mark f g N C J ∧
      ∀ s ∈ A, Lace s f b (B*demand m s)

theorem supply : ∃ (C J : ℕ) (b B : ℝ), Source C J b B := by
  let c := (4:ℕ)*2^10000
  let r := (2:ℕ)*2^5000
  let k := shifts 5000 c
  have hc : 0 < c := by unfold c;positivity
  have hr : 0 < r := by unfold r;positivity
  have hk : 0 < k := Nat.succ_pos _
  have hx : 0 < (c:ℝ)*r := mul_pos (Nat.cast_pos.mpr hc) (Nat.cast_pos.mpr hr)
  have hy : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hz : 0 < (k:ℝ)*(c*r*6) := mul_pos hy (mul_pos hx (by norm_num))
  refine ⟨k*(k*(c*r*Trident.ceiling)),factor c,(k:ℝ)*(c*r*6),(k:ℝ)*(c*r*(c*(bill*(6*2^5000)))),
    Nat.mul_pos hk (Nat.mul_pos hk (Nat.mul_pos (Nat.mul_pos hc hr) Trident.ceiling_pos)),
    by unfold factor; positivity,
    hz,mul_pos hy (mul_pos hx (mul_pos (Nat.cast_pos.mpr hc) (mul_pos bill_pos (by positivity)))),?_⟩
  intro m N inst hm hn₀ hu₀ A h
  have hm' : 12500 ≤ m := le_trans (by decide : 12500 ≤ 100000000) hm
  obtain ⟨p,hp,hp',hp'',hn,hu⟩ := radix_prime hm'
  let : Fact p.Prime := ⟨hp⟩
  have hN : N ≤ c*p^5000 := by
    rw [pow_succ,mul_comm] at hu₀
    unfold c
    rw [mul_assoc]
    exact hu₀.trans (Nat.mul_le_mul_left _ hu)
  obtain ⟨Ω,i,j,f,g,hf,hl⟩ := decorated hp' hc (hn.trans hn₀) hN (h.lists hm hp'')
  refine ⟨Ω,i,j,f,g,hf,?_⟩
  intro s hs
  apply Lace.relax (hl s hs)
  · exact hz
  change (k:ℝ)*(c*r*(c*(bill * rate p s))) ≤ (k:ℝ)*(c*r*(c*(bill*(6*2^5000))))*demand m s
  rw [mul_assoc (k:ℝ),mul_assoc ((c:ℝ)*r),mul_assoc (c:ℝ) (bill*(6*2^5000)),mul_assoc bill]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (rate_demand hm' hp'' hu s) bill_pos.le) (Nat.cast_nonneg c))
      hx.le) hy.le

end Erdos749.Dune
