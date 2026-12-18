import Erdos749.Mixed

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Packets

variable {p k : ℕ} [Fact p.Prime]

/-!
A quadratic shear gives the support bound *independent of the degree*.
Only the two trivial permutations of a pair can collide for every shear.
-/

def gross (S : Finset ℕ) := ∑ t ∈ pairs S, ways S S (total t)

lemma gross_support (S : Finset ℕ) :
    S.card ^ 4 ≤ (support S).card * gross S := by
  have hm : ∀ t ∈ pairs S, total t ∈ support S :=
    fun t ht => mem_image_of_mem total ht
  have h₁ := sum_fiberwise_of_maps_to' hm (fun _ => (1:ℕ))
  have h₂ := sum_fiberwise_of_maps_to' hm (ways S S)
  simp only [sum_const, smul_eq_mul, mul_one, pairs, card_product] at h₁
  simp only [sum_const, smul_eq_mul] at h₂
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (support S) (fun _ => (1:ℕ)) (ways S S)
  simp only [one_mul, sum_const, smul_eq_mul, mul_one, sq] at hh
  change (∑ j ∈ support S, ways S S j) = S.card * S.card at h₁
  change (∑ j ∈ support S, ways S S j * ways S S j) = gross S at h₂
  rw [h₁,h₂] at hh
  convert hh using 1
  ring

lemma gross_graph (f : (ZMod p)[X]) :
    gross (graph f) = ∑ x : ZMod p, ∑ y : ZMod p,
      ways (graph f) (graph f) (encode f x + encode f y) := by
  rw [gross, sum_product]
  simp only [graph, sum_image (encode_inj f).injOn, total]

def meet (f : (ZMod p)[X]) (x y z : ZMod p) :=
  encode f x + encode f y = encode f z + encode f (x+y-z)

lemma ways_meet (f : (ZMod p)[X]) (x y : ZMod p) :
    ways (graph f) (graph f) (encode f x + encode f y) ≤
    ∑ z : ZMod p, if meet f x y z then 1 else 0 := by
  rw [← card_filter]
  refine card_le_card_of_injOn (fun t : Pair => (t.1 : ZMod p)) ?_ ?_
  · intro t ht
    obtain ⟨⟨ha,hb⟩,he⟩ := mem_solutions.mp ht
    obtain ⟨u,_,hu⟩ := mem_image.mp ha
    obtain ⟨v,_,hv⟩ := mem_image.mp hb
    rw [← hu, ← hv] at he
    have hc := congrArg (Nat.cast : ℕ → ZMod p) he
    simp only [Nat.cast_add, encode_low] at hc
    have h : x+y-u = v := by rw [← hc]; ring
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _,?_⟩
    change meet f x y t.1
    rw [meet, ← hu, encode_low, h]
    exact he.symm
  · intro t ht u hu h
    obtain ⟨⟨ha,_⟩,he⟩ := mem_solutions.mp ht
    obtain ⟨⟨hb,_⟩,he'⟩ := mem_solutions.mp hu
    have hh := graph_inj _ ha hb h
    exact Prod.ext hh (by omega)

lemma meet_difference {f g : (ZMod p)[X]} {x y z : ZMod p}
    (h : meet f x y z) (h' : meet g x y z) :
    eval x f + eval y f + (eval z g + eval (x+y-z) g) =
      eval x g + eval y g + (eval z f + eval (x+y-z) f) := by
  unfold meet encode at h h'
  have he : (eval x f).val + (eval y f).val +
      ((eval z g).val + (eval (x+y-z) g).val) =
      (eval x g).val + (eval y g).val + ((eval z f).val + (eval (x+y-z) f).val) := by
    apply Nat.eq_of_mul_eq_mul_left (Fact.out (p := p.Prime)).pos
    linarith only [h,h']
  simpa only [Nat.cast_add, ZMod.natCast_zmod_val] using
    congrArg (Nat.cast : ℕ → ZMod p) he

lemma meet_unique (hp : 2 < p) (c : Coeff p k) {a b x y z : ZMod p}
    (hx : z ≠ x) (hy : z ≠ y) (ha : meet (poly c a) x y z) (hb : meet (poly c b) x y z) :
    a = b := by
  have hh := meet_difference ha hb
  simp only [poly, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hh
  have he : (a-b) * (2 * (z-x) * (z-y)) = 0 := by
    linear_combination -hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right
    (mul_ne_zero (mul_ne_zero (prime_two hp) (sub_ne_zero.mpr hx)) (sub_ne_zero.mpr hy)))

lemma meet_count (hp : 2 < p) (c : Coeff p k) (x y z : ZMod p) :
    (∑ a : ZMod p, if meet (poly c a) x y z then 1 else 0) ≤
    1 + (if z = x then p else 0) + (if z = y then p else 0) := by
  rw [← card_filter]
  have hu : (univ.filter (fun a => meet (poly c a) x y z)).card ≤ p := by
    apply (card_filter_le _ _).trans
    rw [card_univ, ZMod.card]
  by_cases hx : z = x
  · rw [ite_eq_left hx]; omega
  by_cases hy : z = y
  · rw [ite_eq_left hy]; omega
  rw [ite_eq_right hx, ite_eq_right hy, add_zero, add_zero]
  exact card_le_one.mpr fun _ ha _ hb => meet_unique hp c hx hy
    (mem_filter.mp ha).2 (mem_filter.mp hb).2

lemma pair_average (hp : 2 < p) (c : Coeff p k) (x y : ZMod p) :
    ∑ a : ZMod p, ways (graph (poly c a)) (graph (poly c a))
      (encode (poly c a) x + encode (poly c a) y) ≤ 3*p := by
  apply (sum_le_sum (s := univ) (fun a _ => ways_meet (poly c a) x y)).trans
  rw [sum_comm]
  apply (sum_le_sum (s := univ) (fun z _ => meet_count hp c x y z)).trans
  rw [sum_add_distrib, sum_add_distrib]
  simp [ZMod.card]
  omega

theorem shear_average (hp : 2 < p) (c : Coeff p k) :
    (∑ a : ZMod p, gross (graph (poly c a))) ≤ 3*p^3 := by
  simp_rw [gross_graph]
  rw [sum_comm]
  calc
    _ ≤ ∑ _x : ZMod p, ∑ _y : ZMod p, 3*p := by
      refine sum_le_sum fun x _ => ?_
      rw [sum_comm]
      exact sum_le_sum (fun y _ => pair_average hp c x y)
    _ = _ := by simp [ZMod.card]; ring

end Erdos749.Packets
