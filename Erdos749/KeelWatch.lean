import Erdos749.KeelMenu

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Keel
open Trellis Harbor Splice Timber Page

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


open Jetty (Ready Near indices index_mem pivot pivot_good crossing gate rung stop hops firstTilt
  laterTilt priceFactor chance charge toll levy)

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ : Mark n} {jₗ : Mark l} {Y : Finset ℕ}
open Jetty (sum_val unique_residue lift_fibre)
variable {B b₀ : ℝ} {z : Word n}
variable {W : Zone}
open Jetty (fill fill_eq)

open Jetty (total_toll charge_nonneg)
variable {Ω : Type} [Fintype Ω] {f : Ω → Finset (Word (lane n).width)}

lemma toll_bound (h : Ready n L B) (hF : earlier L F n)
    (hg : Good n W) {A : Finset (Word (lane n).width)}
    (hw : A ∈ options F n W) :
    demand (lane n).width A ≤ toll n W.save := by
  have ha := hg.save_le
  apply max_le
  · have hh : (1:ℝ) ≤ purse n := by exact_mod_cast purse_one n
    unfold toll
    exact (one_div_le_one_div_of_le (by positivity : 0 < (2:ℝ)^(W.save/5000))
      (pow_le_pow_right₀ (by norm_num) (by omega))).trans
      (div_le_div_of_nonneg_right (one_le_pow₀ hh) (by positivity))
  · unfold toll
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have he := Nat.mul_le_mul_right (2^(W.save/5000)) (option_cost h hF hg hw)
    rw [mul_assoc, ← pow_add] at he
    exact_mod_cast he.trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (by decide) (by omega :
        (lane n).width-W.save+W.save/5000 ≤ (lane n).width)))

def Source (F : Fleet) (n : ℕ) (b₀ B : ℝ)
    (f : Ω → Finset (Word (lane n).width)) :=
  ∀ A ∈ ordinary F n, ∀ t,
    Light (fun i => (mixed A (f i) t : ℝ)) b₀ (B*demand (lane n).width A)

def Watched (F : Fleet) (P : Plate n) (b₀ : ℝ) (W : Zone) (t : ℝ) :=
  ∀ θ : Focus n W, (volume F P W θ:ℝ) ≤ priceFactor b₀ * (lane n).width / t

lemma focus_menu (hg : Good n W) :
    ((univ : Finset (Focus n W)).card:ℝ) ≤ exp (10*(lane n).width) := by
  apply menu_bound
  rw [card_univ,Fintype.card_prod,word_card,word_card,← pow_add,
    show 4 = 2^2 by decide, ← pow_mul]
  have hw := hg.depth
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma watch {t : ℝ} (h : Ready n L B) (hF : earlier L F n)
    (hb : 0 < b₀) (hB : 0 < B) (hs : Source F n b₀ B f)
    (hw : W ∈ zones n)
    (ht : 0 < t) (he : exp t * Jetty.charge n W.save ≤ (lane n).width) :
    Safe (fun w : Mark n → Ω => Watched F (f ∘ w) b₀ W t) (chance n) := by
  let D := fun (θ : Focus n W) (w : Mark n → Ω) =>
    (volume F (f ∘ w) W θ:ℝ) ≤ priceFactor b₀ * (lane n).width / t
  have hg := zones_good h hw
  have hh (θ : Focus n W) : Safe (D θ) (exp (-20*(lane n).width)) := by
    have hu := volume_light (F:=F) (W:=W) (M:=B*toll n W.save) (f:=f) hb
      (fun A ha t => (hs _ (included F hw ha) t).weaken hb
        (mul_le_mul_of_nonneg_left (toll_bound h hF hg ha) hB.le)) θ
    have hp : 0 ≤ B*toll n W.save := by unfold toll; positivity
    have hv := light_larger (by positivity) (show 4*b₀ ≤ 32*b₀ by linarith)
      (by positivity) hu
    exact tail_budget ht (by positivity : 0 < 32*b₀)
      (hv.weaken (by positivity) ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (by norm_num : (4:ℝ) ≤ 32) hp) (by positivity)).trans
        (total_toll h hB (copies_few h.old) W.save))) (charge_nonneg ..) he
  refine ((safe_each univ D (fun θ _ => hh θ)).mono
    (fun _ hw θ => hw θ (mem_univ _))).weaken ?_
  refine (mul_le_mul_of_nonneg_right (focus_menu hg) (exp_pos _).le).trans_eq ?_
  rw [chance, ← exp_add]
  congr 1
  ring

open Jetty (chance_total chance_le first_tilt later_tilt later_pos rung_min)

set_option exponentiation.threshold 1024 in
lemma pitch_budget (h : Ready n L B) : purse n ^ 2 ≤ pitch n :=
  (Nat.pow_le_pow_right (purse_pos n) (by decide : 2 ≤ 800)).trans h.old.reserve

lemma pitch_radius (h : Ready n L B) : radius n ≤ pitch n :=
  h.holds.trans (((pow_one _).symm.le.trans (Nat.pow_le_pow_right (purse_pos n) (by decide : 1 ≤ 2))).trans
    (pitch_budget h))

structure Forward (F : Fleet) (P : Plate n) (b₀ : ℝ) : Prop where
  inner : Watched F P b₀ (center n) (firstTilt n)
  middle : ∀ j ∈ hops n, Watched F P b₀ (middleZone n j) (laterTilt (rung n j))
  outer : ∀ s ∈ slots n, Watched F P b₀ (Keel.outer n s) (laterTilt (pitch n))

lemma forward (h : Ready n L B) (hF : earlier L F n)
    (hb : 0 < b₀) (hB : 0 < B) (hs : Source F n b₀ B f) :
    Safe (fun w : Mark n → Ω => Forward F (f ∘ w) b₀) (3/8) := by
  have hi := (watch h hF hb hB hs (W := center n) (mem_insert_self ..)
    (half_pos h.log_pos) (first_tilt h)).weaken (chance_le h)
  let D := fun j (w : Mark n → Ω) =>
    Watched F (f ∘ w) b₀ (middleZone n j) (laterTilt (rung n j))
  have hm : Safe (fun w => ∀ j ∈ hops n,D j w) (1/8) := by
    refine (safe_each (hops n) D (a:=chance n) ?_).weaken
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast Jetty.hops_length n) (exp_pos _).le).trans
        (chance_total h))
    intro j hj
    exact watch h hF hb hB hs (W := middleZone n j)
      (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hj)))
      (later_pos (rung_min n j)) (later_tilt h (rung_min n j))
  let E := fun s (w : Mark n → Ω) =>
    Watched F (f ∘ w) b₀ (outer n s) (laterTilt (pitch n))
  have ho : Safe (fun w => ∀ s ∈ slots n,E s w) (1/8) := by
    refine (safe_each (slots n) E (a:=chance n) ?_).weaken
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast slots_length h) (exp_pos _).le).trans
        (chance_total h))
    intro s hs'
    exact watch h hF hb hB hs (W := outer n s)
      (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hs')))
      (later_pos (pitch_radius h)) (later_tilt h (pitch_radius h))
  exact ((hi.both (hm.both ho)).mono (fun _ hw => ⟨hw.1,hw.2.1,hw.2.2⟩)).weaken (by norm_num)

end Erdos749.Keel
