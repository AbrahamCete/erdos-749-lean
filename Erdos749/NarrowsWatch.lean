import Erdos749.NarrowsTilt

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Roof roof attic lifts Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {R : Plate l} {F : Fleet} {A : Set ℕ} {b₀ B : ℝ}
  {W : Finset (Word (desk n).width)}

variable {Ω : Type} [Fintype Ω] {f : Ω → Finset (Word (desk n).width)}

def Source (A : Set ℕ) (F : Fleet) (n L : ℕ) (b₀ B : ℝ)
    (f : Ω → Finset (Word (desk n).width)) :=
  ∀ W ∈ ordinary A F L n, ∀ t,
    Light (fun i => (mixed W (f i) t : ℝ)) b₀ (B*demand (desk n).width W)

def toll (b₀ : ℝ) (n l : ℕ) := (1+20*(16*b₀))*(desk n).width/tilt n l

def Lookout (A : Set ℕ) (F : Fleet) (L : ℕ) (b₀ : ℝ) (P : Plate n) :=
  ∀ l ∈ patrol F L n, ∀ θ, (volume A (F l) P θ:ℝ) ≤ toll b₀ n l

lemma one_focus (ha : Roof K A) (h : Ready n K L B) (sn : Start n)
    (hb : 0 < b₀) (hB : 0 < B) (hf : Source A F n L b₀ B f)
    (hl : l ∈ patrol F L n) (θ : Focus n l) :
    Safe (fun w : Mark n → Ω => (volume A (F l) (f ∘ w) θ:ℝ) ≤ toll b₀ n l)
      (exp (-20*(desk n).width)) := by
  apply tail_budget (tilt_pos h l) (by positivity)
    (volume_light hb _ θ) _ (tilted h hB l)
  · intro E he t
    exact (hf _ (included A hl he) t).weaken hb (charge h hB (option_cost ha h sn hl he))
  unfold massCost; positivity

def frames (F : Fleet) (L n : ℕ) :=
  (patrol F L n).sigma fun l => (univ : Finset (Focus n l))

lemma frame_size (h : Ready n K L B) (F : Fleet) :
    (frames F L n).card ≤ 2^(12*(desk n).width) := by
  unfold frames
  rw [card_sigma]
  apply le_trans (sum_le_card_nsmul _ _ (2^(4*(desk n).width)) ?_)
  · rw [smul_eq_mul]
    apply (Nat.mul_le_mul_right _ (length_patrol ..)).trans
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := h.cheap;omega)
  intro l hl
  rw [card_univ,Fintype.card_prod,word_card,Fintype.card_prod,word_card,word_card,← pow_add,← pow_add,
    show 4 = 2^2 by decide, ← pow_mul]
  have hw := h.old.dw_min
  norm_num at hw
  exact Nat.pow_le_pow_right (by decide) (by have := slice_small (patrol_mem.mp hl).1;omega)

theorem forward (ha : Roof K A) (h : Ready n K L B) (sn : Start n)
    (hb : 0 < b₀) (hB : 0 < B) (hf : Source A F n L b₀ B f) :
    Safe (fun w : Mark n → Ω => Lookout A F L b₀ (f ∘ w)) (1/8) := by
  have he := exponential_menu h.width (frames F L n) (menu_bound _ (frame_size h F))
    (fun p w => (volume A (F p.1) (f ∘ w) p.2 : ℝ) ≤ toll b₀ n p.1)
    (fun p hp => one_focus ha h sn hb hB hf (mem_sigma.mp hp).1 p.2)
  exact he.mono (fun _ hw l hl θ => hw ⟨l,θ⟩ (mem_sigma.mpr ⟨hl,mem_univ _⟩))

end Erdos749.Narrows
