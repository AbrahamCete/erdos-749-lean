import Erdos749.NarrowsCoverage

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

open Trident (spread_light spread_bound flex_eq)
open Page (Covers)

structure Flexible (C : ℕ) (b B : ℝ) : Prop where
  cpos : 0 < C
  bpos : 0 < b
  Bpos : 0 < B
  supply : ∀ n, 100000000 ≤ (desk n).width → ∀ A : Finset (Finset (Face n)),
    Sized (desk n).width A ∅ →
    ∃ (Ω : Type) (_ : Fintype Ω) (_ : Nonempty Ω) (f : Ω → Finset (Face n)),
      (∀ w v, Covers (f w) (f v)) ∧
      (∀ w v, Bound (outfit n (f w)) (outfit n (f v)) C) ∧
      ∀ s ∈ A, ∀ t,
        Light (fun w => (mixed s (outfit n (f w)) t : ℝ)) b (B*demand (desk n).width s)

theorem flexible : ∃ (C : ℕ) (b B : ℝ), Flexible C b B := by
  obtain ⟨C,b,B,h⟩ := Trident.flexible
  have hC := h.cpos
  have hb := h.bpos
  have hB := h.Bpos
  refine ⟨3*(3*C),3*b,3*B,by positivity,by positivity,by positivity,?_⟩
  intro n hn A hA
  obtain ⟨Ω,i,j,f,hf,hc,hl⟩ := h.supply _ (lo n) hn A hA
  have hu : (Page.moves (inner n).width (desk n).width).card ≤ 3 :=
    (card_insert_le ..).trans (Nat.succ_le_succ card_le_two)
  refine ⟨Ω,i,j,f,hf,?_,?_⟩
  · intro w v
    rw [outfit,outfit,flex_eq,flex_eq (inner n).width (Page.flex (lo n) (f v))]
    exact spread_bound (hc w v) hu
  intro s hs t
  unfold outfit
  rw [mul_assoc 3 B]
  simpa only [flex_eq,Nat.cast_ofNat] using
    spread_light h.bpos hu ⟨0,mem_insert_self ..⟩ (hl s hs) t

end Erdos749.Narrows
