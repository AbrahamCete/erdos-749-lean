import Erdos749.SpliceScale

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

def quota (D : Lane n) (L k : ℕ) (W : Finset (Word D.width)) : ℕ :=
  if W.card ≤ 2^(D.width-D.a) then L else L*k*2^D.bump

lemma small_price (hd : Scale D k B) (hL : Fee b₀ B L) (hb : 0 < b₀) (hB : 0 < B)
    (hw : W.card ≤ 2^(D.width-D.a)) {X : Ω → ℝ}
    (h : Light X (4*b₀) (2*k*(4*(B*demand D.width W)))) :
    Safe (fun w => X w ≤ L) (exp (-20*D.width)) := by
  have ha := hd.pos
  have hp : (0:ℝ) < D.a/4 := by positivity
  have hu := demand_pos D.width W
  have hs := tail_budget hp (by positivity) h (by positivity)
    ((hd.low hB hw).trans hd.width_pos)
  apply hs.mono
  intro w ht
  apply ht.trans
  rw [div_le_iff₀ hp]
  have hw' : (D.width:ℝ) ≤ 2^25*D.a := by exact_mod_cast hd.wide
  nlinarith [mul_le_mul_of_nonneg_right hL.small (Nat.cast_nonneg D.a)]

lemma large_price (hd : Scale D k B) (hL : Fee b₀ B L) (hb : 0 < b₀) (hB : 0 < B)
    (hw : W.card ≤ 2^(D.width+D.bump)) {X : Ω → ℝ}
    (h : Light X (4*b₀) (2*k*(4*(B*demand D.width W)))) :
    Safe (fun w => X w ≤ (L:ℝ)*k*2^D.bump) (exp (-20*D.width)) := by
  refine (h.tail (by positivity) (by norm_num : (0:ℝ) ≤ 1) _).weaken
    (exp_le_exp.mpr ((div_le_iff₀ (by positivity)).mpr ?_))
  have hk : (1:ℝ) ≤ k := by exact_mod_cast hd.many
  have hm : (D.width:ℝ) ≤ 2^D.bump := by exact_mod_cast hd.ample
  have hu := cap_demand hw
  have hr : (exp 1 - 1) * demand D.width W ≤ 3 * 2^D.bump :=
    mul_le_mul (by linarith [exp_one_lt_d9]) hu (demand_pos _ _).le (by norm_num)
  have he := mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (k:ℝ)*B)
  have ht := mul_le_mul_of_nonneg_right hL.large (by positivity : 0 ≤ (k:ℝ)*2^D.bump)
  have hy : (D.width:ℝ) ≤ k*(2:ℝ)^D.bump := hm.trans (le_mul_of_one_le_left
    (by positivity) hk)
  linarith [mul_le_mul_of_nonneg_left hy hb.le]

lemma price_law (hd : Scale D k B) (hL : Fee b₀ B L) (hb : 0 < b₀) (hB : 0 < B)
    (hw : W.card ≤ 2^(D.width+D.bump))
    (h : ∀ t, Light (fun i => (mixed W (f i) t : ℝ)) b₀ (B*demand D.width W))
    (t : Word D.width) :
    Safe (fun w : Dice Ω n k => ((print D f w).query W t).card ≤ quota D L k W)
      (exp (-20*D.width)) := by
  have hu := query_light (k := k) hb h t
  unfold quota
  split
  · rename_i he
    exact (small_price hd hL hb hB he hu).mono (fun _ hw => Nat.cast_le.mp hw)
  · exact (large_price hd hL hb hB hw hu).mono (fun _ ht => by exact_mod_cast ht)


structure Routine (D : Lane n) (A : Finset (Finset (Word D.width))) : Prop where
  number : A.card ≤ 2^D.width
  size : ∀ W ∈ A, W.card ≤ 2^(D.width+D.bump)

def Regular (P : Packet D k) (A : Finset (Finset (Word D.width))) (L : ℕ) :=
  ∀ W ∈ A, ∀ t, (P.query W t).card ≤ quota D L k W

lemma menu_bound {m : ℕ} {I : Type} (s : Finset I) (hs : s.card ≤ 2^(12*m)) :
    (s.card:ℝ) ≤ exp (10*m) := by
  refine (Nat.cast_le.mpr hs).trans ?_
  rw [Nat.cast_pow, Nat.cast_ofNat, ← log_le_log_iff (by positivity) (by positivity),
    log_pow, log_exp]
  push_cast
  nlinarith [log_two_lt_d9]

theorem routine (hd : Scale D k B) (hL : Fee b₀ B L) (hb : 0 < b₀) (hB : 0 < B)
    {A : Finset (Finset (Word D.width))} (ha : Routine D A)
    (h : ∀ W ∈ A, ∀ t, Light (fun i => (mixed W (f i) t : ℝ)) b₀ (B*demand D.width W)) :
    Safe (fun w : Dice Ω n k => Regular (print D f w) A L) (1/8) := by
  let T := A ×ˢ (univ : Finset (Word D.width))
  have hs : T.card ≤ 2^(12*D.width) := by
    unfold T
    rw [card_product, card_univ, word_card]
    refine (Nat.mul_le_mul_right _ ha.number).trans ?_
    rw [show 4 = 2^2 by decide, ← pow_mul, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he := exponential_menu hd.width_pos T (menu_bound T hs)
    (fun p w => ((print D f w).query p.1 p.2).card ≤ quota D L k p.1)
    (fun p hp => price_law hd hL hb hB (ha.size p.1 (mem_product.mp hp).1)
      (h p.1 (mem_product.mp hp).1) p.2)
  exact he.mono (fun _ hw W hW t => hw (W,t) (mem_product.mpr ⟨hW,mem_univ t⟩))

lemma Regular.short {A : Finset (Finset (Word D.width))} (hr : Regular P A L)
    (hW : W ∈ A) (hw : W.card ≤ 2^(D.width-D.a)) (t : Word D.width) :
    (P.query W t).card ≤ L := by
  simpa only [quota, ite_eq_left hw] using hr W hW t

lemma Regular.long {A : Finset (Finset (Word D.width))} (hr : Regular P A L)
    (hk : 0 < k) (hW : W ∈ A) (t : Word D.width) :
    (P.query W t).card ≤ L*k*2^D.bump := by
  apply (hr W hW t).trans
  unfold quota
  split
  · rw [mul_assoc]
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact le_rfl

end Erdos749.Splice
