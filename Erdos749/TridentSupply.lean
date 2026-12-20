import Erdos749.TridentCoded

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trident
open Trellis Harbor

open scoped BigOperators
open Function
open Page (Covers)
open Erdos749.Packets.Lift (Slopes slopes_exist two_roots)
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


variable {b B : ℝ}

/-- The whole family covers by every pair of seeds, without exceptions.
The input menu need only use the ordinary list of Trellis. -/
structure Complete (C : ℕ) (b B : ℝ) : Prop where
  cpos : 0 < C
  bpos : 0 < b
  Bpos : 0 < B
  supply : ∀ m : ℕ, 100000000 ≤ m → ∀ A : Finset (Finset (Word m)), Sized m A ∅ →
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (f : Ω → Finset (Word m)),
      (∀ w v, Covers (f w) (f v)) ∧ (∀ w v, Bound (f w) (f v) C) ∧
      ∀ s ∈ A, ∀ t, Light (fun w => (mixed s (f w) t : ℝ)) b (B*demand m s)

theorem supply : ∃ (C : ℕ) (b B : ℝ), Complete C b B := by
  let c := (2:ℕ)^10000
  let r := (2:ℕ)*2^5000
  let k := shifts 5000 c
  have hc : 0 < c := by unfold c;positivity
  have hr : 0 < r := by unfold r;positivity
  have hk : 0 < k := Nat.succ_pos _
  have hx : 0 < (c:ℝ)*r := mul_pos (Nat.cast_pos.mpr hc) (Nat.cast_pos.mpr hr)
  have hy : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have hz : 0 < (k:ℝ)*(c*r*6) := mul_pos hy (mul_pos hx (by norm_num))
  refine ⟨k*(k*(c*r*ceiling)),(k:ℝ)*(c*r*6),(k:ℝ)*(c*r*(bill*(6*2^5000))),
    Nat.mul_pos hk (Nat.mul_pos hk (Nat.mul_pos (Nat.mul_pos hc hr) ceiling_pos)),
    hz,mul_pos hy (mul_pos hx (mul_pos bill_pos (by positivity))),?_⟩
  intro m hm A h
  have hm' : 12500 ≤ m := le_trans (by decide : 12500 ≤ 100000000) hm
  obtain ⟨p,hp,hp',hp'',hn,hu⟩ := radix_prime hm'
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨Ω,i,j,f,hf,hb,hl⟩ := Trident.words hp' hc hn hu (h.lists hm hp'')
  refine ⟨Ω,i,j,f,hf,hb,?_⟩
  intro s hs t
  apply (hl s hs t).weaken
  · exact hz
  change (k:ℝ)*(c*r*(bill * rate p s)) ≤ (k:ℝ)*(c*r*(bill*(6*2^5000)))*demand m s
  rw [mul_assoc (k:ℝ),mul_assoc ((c:ℝ)*r),mul_assoc bill]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (rate_demand hm' hp'' hu s) bill_pos.le)
      hx.le) hy.le

lemma size {s : Finset (Word m)} (h : Covers s s) (hc : Bound s s C) :
    4^m ≤ s.card^2 ∧ s.card^2 ≤ C*4^m := by
  have hl : (1:ℝ) ≤ 𝔼 z, (mixed s s z:ℝ) := by
    simpa only [Fintype.expect_const] using avg_le (f:=fun _ => (1:ℝ))
      (g:=fun z => (mixed s s z:ℝ)) (fun z => by exact_mod_cast mixed_hit.mpr (h z))
  have hu : (𝔼 z, (mixed s s z:ℝ)) ≤ C := by
    simpa only [Fintype.expect_const] using avg_le (f:=fun z => (mixed s s z:ℝ))
      (g:=fun _ => (C:ℝ)) (fun z => by exact_mod_cast hc z)
  rw [mixed_avg,word_card,le_div_iff₀ (by positivity),one_mul,← sq] at hl
  rw [mixed_avg,word_card,div_le_iff₀ (by positivity),← sq] at hu
  exact_mod_cast And.intro hl hu

structure Flexible (C : ℕ) (b B : ℝ) : Prop where
  cpos : 0 < C
  bpos : 0 < b
  Bpos : 0 < B
  supply : ∀ m a : ℕ, 100000000 ≤ m → ∀ A : Finset (Finset (Word m)), Sized m A ∅ →
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (f : Ω → Finset (Word m)),
      (∀ w v, Covers (f w) (f v)) ∧
      (∀ w v, Bound (Page.flex a (f w)) (Page.flex a (f v)) C) ∧
      ∀ s ∈ A, ∀ t, Light (fun w => (mixed s (Page.flex a (f w)) t : ℝ)) b (B*demand m s)

lemma flex_eq (a : ℕ) (s : Finset (Word m)) : Page.flex a s = spreadBy (Page.moves a m) s := by
  ext
  simp only [Page.flex,spreadBy,mem_biUnion]

theorem flexible : ∃ (C : ℕ) (b B : ℝ), Flexible C b B := by
  obtain ⟨C,b,B,h⟩ := Trident.supply
  have hC := h.cpos
  have hb := h.bpos
  have hB := h.Bpos
  refine ⟨3*(3*C),3*b,3*B,by positivity,by positivity,by positivity,?_⟩
  intro m a hm A hA
  obtain ⟨Ω,i,j,f,hf,hc,hl⟩ := h.supply m hm A hA
  have hu : (Page.moves a m).card ≤ 3 := (card_insert_le ..).trans (Nat.succ_le_succ card_le_two)
  refine ⟨Ω,i,j,f,hf,?_,?_⟩
  · intro w v
    rw [flex_eq,flex_eq]
    exact spread_bound (hc w v) hu
  intro s hs t
  simp only [flex_eq,mul_assoc 3 B]
  simpa only [Nat.cast_ofNat] using spread_light h.bpos hu ⟨0,mem_insert_self ..⟩ (hl s hs) t

end Erdos749.Trident
