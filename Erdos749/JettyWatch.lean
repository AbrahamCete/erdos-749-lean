import Erdos749.JettyTilt

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}
variable {L Q C : ℕ} {u v : Bool} {P : Shell n k} {R : Shell l j}
variable {U V : Word n} {Y : Finset ℕ}

variable {K : ℕ → ℕ}
variable {F : Fleet K} {z : Word n}

variable {b₀ B : ℝ}

variable {Ω : Type} [Fintype Ω] {f : Ω → Finset (Word (lane n).width)}

def Source (F : Fleet K) (n : ℕ) (b₀ B : ℝ)
    (f : Ω → Finset (Word (lane n).width)) :=
  ∀ W, W ∈ ordinary F n ∨ W ∈ rare F n → ∀ t,
    Light (fun i => (mixed W (f i) t : ℝ)) b₀ (B*demand (lane n).width W)

def priceFactor (b₀ : ℝ) := 1+20*(32*b₀)

def Watched (F : Fleet K) (P : Shell n k) (b₀ : ℝ) (a b : ℕ) (t : ℝ) :=
  ∀ θ : Focus n b, (volume F P a b θ:ℝ) ≤ priceFactor b₀ * (lane n).width / t

def chance (n : ℕ) := exp (-10*(lane n).width)

lemma focus_menu (hn : Mature n) (hb : b ≤ (lane n).width) :
    ((univ : Finset (Focus n b)).card:ℝ) ≤ exp (10*(lane n).width) := by
  apply menu_bound
  rw [card_univ,Fintype.card_prod,word_card,word_card,← pow_add,
    show 4 = 2^2 by decide, ← pow_mul]
  have hw := hn.width_lower
  have he := depth_le n b
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma watch {t : ℝ} (h : Ready n L B) (hF : earlier L F n)
    (hb : 0 < b₀) (hB : 0 < B) (hk : k ≤ purse n^3)
    (hs : Source F n b₀ B f)
    (ha : a ≤ (lane n).width) (hd : b ≤ (lane n).width)
    (hp : ∀ W ∈ options F n a b, W ∈ ordinary F n ∨ W ∈ rare F n)
    (ht : 0 < t) (he : exp t * charge n a ≤ (lane n).width) :
    Safe (fun w : Dice Ω n k =>
      Watched F (Splice.print (lane n) f w) b₀ a b t) (chance n) := by
  let D := fun (θ : Focus n b) (w : Dice Ω n k) =>
    (volume F (Splice.print (lane n) f w) a b θ:ℝ) ≤ priceFactor b₀ * (lane n).width / t
  have hh (θ : Focus n b) : Safe (D θ) (exp (-20*(lane n).width)) := by
    have hu := volume_light (F:=F) (a:=a) (b:=b) (M:=B*toll n a) (f:=f) hb
      (fun W hw t => (hs _ (hp W hw) t).weaken hb
        (mul_le_mul_of_nonneg_left (toll_bound h hF ha hw) hB.le)) k θ
    exact tail_budget ht (by positivity : 0 < 32*b₀)
      (hu.weaken (by positivity) (total_toll h hB hk a)) (charge_nonneg ..) he
  refine ((safe_each univ D (fun θ _ => hh θ)).mono
    (fun _ hw θ => hw θ (mem_univ _))).weaken ?_
  refine (mul_le_mul_of_nonneg_right (focus_menu h.old hd) (exp_pos _).le).trans_eq ?_
  rw [chance, ← exp_add]
  congr 1
  ring

lemma chance_total (h : Ready n L B) :
    (n:ℝ)*chance n ≤ 1/8 := by
  have he : (n:ℝ) ≤ exp (lane n).width := by
    rw [← log_le_log_iff (by exact_mod_cast h.old.positive) (exp_pos _), log_exp]
    have hh : (epoch n:ℝ)+1 ≤ (lane n).width := by exact_mod_cast h.span_le.trans h.funds
    exact h.old.log_upper.trans hh
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [← exp_add,show ((lane n).width:ℝ) + -10*(lane n).width =
    -(9*(lane n).width) by ring,exp_neg,one_div]
  exact inv_anti₀ (by norm_num : (0:ℝ) < 8)
    (by linarith [add_one_le_exp (9*(lane n).width),h.width])

lemma chance_le (h : Ready n L B) : chance n ≤ 1/8 :=
  le_trans (le_mul_of_one_le_left (exp_pos _).le (by exact_mod_cast h.old.positive))
    (chance_total h)

structure Forward (F : Fleet K) (P : Shell n k) (b₀ : ℝ) : Prop where
  inner : Watched F P b₀ 0 (radius n) (firstTilt n)
  middle : ∀ j ∈ hops n, Watched F P b₀ (rung n j) (stop n j) (laterTilt (rung n j))
  outer : Watched F P b₀ (gate n) (lane n).width (laterTilt (gate n))


lemma forward (h : Ready n L B) (hF : earlier L F n)
    (hb : 0 < b₀) (hB : 0 < B) (hk : k ≤ purse n^3)
    (hs : Source F n b₀ B f) :
    Safe (fun w : Dice Ω n k =>
      Forward F (Splice.print (lane n) f w) b₀) (3/8) := by
  have hi := (watch h hF hb hB hk hs (Nat.zero_le _)
    ((radius_le h).trans (gate_le n))
    (fun _ hw => Or.inl (inner_part F n hw))
    (half_pos h.log_pos) (first_tilt h)).weaken (chance_le h)
  have ho := (watch h hF hb hB hk hs (gate_le n) le_rfl
    (fun _ hw => Or.inr hw)
    (later_pos (radius_le h)) (later_tilt h (radius_le h))).weaken (chance_le h)
  let D := fun j (w : Dice Ω n k) =>
    Watched F (Splice.print (lane n) f w) b₀ (rung n j) (stop n j) (laterTilt (rung n j))
  have hm : Safe (fun w => ∀ j ∈ hops n,D j w) (1/8) := by
    refine (safe_each (hops n) D (a:=chance n) ?_).weaken
      ((mul_le_mul_of_nonneg_right (by exact_mod_cast hops_length n) (exp_pos _).le).trans
        (chance_total h))
    intro j hj
    exact watch h hF hb hB hk hs (rung_max hj)
      ((min_le_right ..).trans (gate_le n))
      (fun _ hw => Or.inl (mid_part F hj hw))
      (later_pos (rung_min n j)) (later_tilt h (rung_min n j))
  exact ((hi.both (hm.both ho)).mono (fun _ hw => ⟨hw.1,hw.2.1,hw.2.2⟩)).weaken (by norm_num)

end Erdos749.Jetty
