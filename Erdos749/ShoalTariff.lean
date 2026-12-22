import Erdos749.ShoalFar

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Shoal
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {Ω : Type} [Fintype Ω] {B b₀ : ℝ} {D : Lane n}
  {W : Finset (Word D.width)} {f : Ω → Finset (Word D.width)}

/-- We can afford a shortened sparse ticket even at the last
unfinished slab of a cluster. -/
structure Tariff (b₀ B : ℝ) (L : ℕ) : Prop extends Fee b₀ B L where
  extra : 4*(1+80*b₀)*2^27 ≤ L

lemma tariff (b₀ B : ℝ) : ∃ L, Tariff b₀ B L := by
  obtain ⟨k,hk⟩ := fee b₀ B
  obtain ⟨L,hL⟩ := exists_nat_gt (max (k:ℝ) (4*(1+80*b₀)*2^27))
  obtain ⟨h,h'⟩ := max_lt_iff.mp hL
  exact ⟨L,⟨hk.pos.trans (Nat.cast_lt.mp h),hk.small.trans h.le,hk.large.trans h.le⟩,h'.le⟩

lemma short_price (hd : Scale D k B) (ha : 2 ≤ D.a) (hL : Tariff b₀ B L)
    (hb : 0 < b₀) (hB : 0 < B) (hc : 64*B ≤ (2:ℝ)^D.bump)
    (hw : W.card ≤ 2^(D.width-D.a/2))
    (h : ∀ t, Light (fun i => (mixed W (f i) t : ℝ)) b₀ (B*demand D.width W))
    (t : Word D.width) :
    Safe (fun w : Tags k → Ω => ((Keel.sample D f w).query W t).card ≤ L)
      (exp (-20*D.width)) := by
  have hh : 0 < D.a/2 := by omega
  have hp : (0:ℝ) < ((D.a/2:ℕ):ℝ)/4 := by positivity
  have hu := demand_pos D.width W
  have he := scan_low hd hB hc hw le_rfl
  have hz : exp (((D.a/2:ℕ):ℝ)/4) * (2*k*(4*(B*demand D.width W))) ≤ (D.width:ℝ) := by
    refine le_trans ?_ hd.width_pos
    have hn : 0 ≤ exp (((D.a/2:ℕ):ℝ)/4) * (k*(B*demand D.width W)) := by positivity
    linarith
  have hs := tail_budget hp (by positivity) (Keel.query_light (k:=k) hb h t)
    (by positivity) hz
  apply hs.mono
  intro w ht
  apply (Nat.cast_le (α:=ℝ)).mp
  apply ht.trans
  rw [div_le_iff₀ hp]
  have hw' : (D.width:ℝ) ≤ 2^27*((D.a/2:ℕ):ℝ) := by
    exact_mod_cast (by have hwid := hd.wide; norm_num at hwid ⊢; omega : D.width ≤ 2^27*(D.a/2))
  nlinarith [mul_le_mul_of_nonneg_right hL.extra (Nat.cast_nonneg (α:=ℝ) (D.a/2))]

theorem short_routine (hd : Scale D k B) (ha : 2 ≤ D.a) (hL : Tariff b₀ B L)
    (hb : 0 < b₀) (hB : 0 < B) (hc : 64*B ≤ (2:ℝ)^D.bump)
    {A : Finset (Finset (Word D.width))} (hr : Routine D A)
    (h : ∀ W ∈ A, ∀ t, Light (fun i => (mixed W (f i) t : ℝ)) b₀ (B*demand D.width W)) :
    Safe (fun w : Tags k → Ω => ∀ W ∈ A, W.card ≤ 2^(D.width-D.a/2) →
      ∀ t, ((Keel.sample D f w).query W t).card ≤ L) (1/8) := by
  let T := (A.filter fun W => W.card ≤ 2^(D.width-D.a/2)) ×ˢ (univ : Finset (Word D.width))
  have hs : T.card ≤ 2^(12*D.width) := by
    unfold T
    rw [card_product, card_univ, word_card]
    refine (Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hr.number)).trans ?_
    rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he := exponential_menu hd.width_pos T (menu_bound T hs)
    (fun p w => ((Keel.sample D f w).query p.1 p.2).card ≤ L)
    (fun p hp => short_price hd ha hL hb hB hc (mem_filter.mp (mem_product.mp hp).1).2
      (h p.1 (mem_filter.mp (mem_product.mp hp).1).1) p.2)
  exact he.mono (fun _ hw W hW hs t =>
    hw (W,t) (mem_product.mpr ⟨mem_filter.mpr ⟨hW,hs⟩,mem_univ t⟩))

end Erdos749.Shoal
