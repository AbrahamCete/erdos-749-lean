import Erdos749.Ways
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Packets

variable {p k : ℕ} [Fact p.Prime]

/-!
Monic polynomials of even degree. The extra perturbation a X² is
redundant at fixed a; varying a gives an elementary energy average.
-/

abbrev Coeff (p k : ℕ) := Fin k → ZMod p

def low (c : Coeff p k) : (ZMod p)[X] :=
  ∑ i : Fin k, C (c i) * X^i.val

def poly (c : Coeff p k) (a : ZMod p) :=
  X^k + (low c + C a * X^2)

lemma low_degree (c : Coeff p k) (hk : 0 < k) : (low c).natDegree < k := by
  apply lt_of_le_of_lt (natDegree_sum_le_of_forall_le (n := k-1) _ _ ?_) (by omega)
  intro i _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

lemma low_coeff (c : Coeff p k) (i : Fin k) : (low c).coeff i.val = c i := by
  rw [low, finsetSum_coeff]
  simp [Fin.val_inj]

lemma low_inj : Function.Injective (low (p := p) (k := k)) := by
  intro c d h
  funext i
  rw [← low_coeff c i, h, low_coeff]

lemma poly_degree (c : Coeff p k) (a : ZMod p) (hk : 2 < k) :
    (poly c a).natDegree = k ∧ (poly c a).leadingCoeff = 1 := by
  have hh : (low c + C a * X^2).natDegree < (X^k : (ZMod p)[X]).natDegree := by
    rw [natDegree_X_pow]
    exact (natDegree_add_le _ _).trans_lt (max_lt (low_degree c (by omega))
      ((natDegree_C_mul_X_pow_le _ _).trans_lt hk))
  rw [poly, natDegree_add_eq_left_of_natDegree_lt hh,
    leadingCoeff_add_of_degree_lt' (degree_lt_degree hh), natDegree_X_pow, leadingCoeff_X_pow]
  exact ⟨rfl,rfl⟩

lemma prime_two (hp : 2 < p) : (2:ZMod p) ≠ 0 := by
  have ht := ZMod.val_cast_of_lt hp
  norm_num at ht
  intro h
  simp [h] at ht

def equation (c : Coeff p k) (a s t : ZMod p) :=
  poly c a + (poly c a).comp (-(X - C s)) - C t

lemma equation_props (c : Coeff p k) (a s t : ZMod p) (hk : 2 < k)
    (he : Even k) (hp : 2 < p) :
    (equation c a s t).natDegree ≤ k ∧ equation c a s t ≠ 0 := by
  obtain ⟨hd,hl⟩ := poly_degree c a hk
  let L : (ZMod p)[X] := -(X - C s)
  have heq : L.natDegree = 1 := by unfold L; rw [natDegree_neg, natDegree_X_sub_C]
  have hl' : L.leadingCoeff = -1 := by unfold L; rw [leadingCoeff_neg, leadingCoeff_X_sub_C]
  have h₁ : ((poly c a).comp L).natDegree = k := by rw [natDegree_comp, hd, heq, mul_one]
  have h₂ : ((poly c a).comp L).leadingCoeff = 1 := by
    rw [leadingCoeff_comp (by rw [heq]; norm_num), hd, hl, hl', he.neg_one_pow, mul_one]
  change (poly c a + (poly c a).comp L - C t).natDegree ≤ k ∧ _ ≠ 0
  constructor
  · apply (natDegree_sub_le _ _).trans
    rw [natDegree_C]
    exact max_le ((natDegree_add_le _ _).trans (max_le hd.le h₁.le)) (Nat.zero_le _)
  · intro h
    have hc : (equation c a s t).coeff k = 2 := by
      have hh := coeff_natDegree (p := poly c a)
      have hh' := coeff_natDegree (p := (poly c a).comp L)
      rw [hd,hl] at hh
      rw [h₁,h₂] at hh'
      change (poly c a + (poly c a).comp L - C t).coeff k = _
      rw [coeff_sub, coeff_add, hh, hh',
        coeff_eq_zero_of_natDegree_lt (show (C t).natDegree < k by rw [natDegree_C]; omega)]
      ring
    rw [h, coeff_zero] at hc
    exact prime_two hp hc.symm

def encode (f : (ZMod p)[X]) (x : ZMod p) := x.val + p * (eval x f).val

def graph (f : (ZMod p)[X]) := Finset.univ.image (encode f)

lemma encode_low (f : (ZMod p)[X]) (x : ZMod p) : (encode f x : ZMod p) = x := by
  simp [encode]

lemma encode_high (f : (ZMod p)[X]) (x : ZMod p) :
    ((encode f x / p : ℕ) : ZMod p) = eval x f := by
  rw [encode, Nat.add_mul_div_left _ _ (Fact.out (p := p.Prime)).pos, Nat.div_eq_of_lt x.val_lt,
    zero_add, ZMod.natCast_zmod_val]

lemma encode_inj (f : (ZMod p)[X]) : Function.Injective (encode f) := by
  intro x y h
  rw [← encode_low f x, h, encode_low]

lemma graph_card (f : (ZMod p)[X]) : (graph f).card = p := by
  rw [graph, card_image_of_injective _ (encode_inj f), card_univ, ZMod.card]

lemma graph_range (f : (ZMod p)[X]) : graph f ⊆ range (p^2) := by
  intro n hn
  obtain ⟨x, _, rfl⟩ := mem_image.mp hn
  rw [mem_range, encode, sq]
  nlinarith [x.val_lt, Nat.mul_le_mul_left p (show (eval x f).val+1 ≤ p from (eval x f).val_lt)]

lemma mem_graph_eval {f : (ZMod p)[X]} {z : ℕ} (h : z ∈ graph f) :
    eval (z : ZMod p) f = ((z / p : ℕ):ZMod p) := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp h
  rw [encode_low, encode_high]

lemma graph_inj (f : (ZMod p)[X]) :
    Set.InjOn (Nat.cast : ℕ → ZMod p) ↑(graph f) := by
  intro u hu v hv h
  obtain ⟨x,_,rfl⟩ := mem_image.mp hu
  obtain ⟨y,_,rfl⟩ := mem_image.mp hv
  rw [encode_low, encode_low] at h
  rw [h]

lemma small_overlap (hk : 0 < k) {c d : Coeff p k} (a : ZMod p) (hcd : c ≠ d) :
    ((graph (poly c a)) ∩ (graph (poly d a))).card < k := by
  let S := (graph (poly c a)) ∩ (graph (poly d a))
  have hs : Set.InjOn (Nat.cast : ℕ → ZMod p) ↑S :=
    (graph_inj _).mono (by intro x hx; exact (mem_inter.mp hx).1)
  have hn : low c - low d ≠ 0 := sub_ne_zero.mpr (fun he => hcd (low_inj he))
  have hsub : (S.image (Nat.cast : ℕ → ZMod p)).val ⊆ (low c - low d).roots := by
    intro x hx
    obtain ⟨z,hz,rfl⟩ := mem_image.mp (Finset.mem_val.mp hx)
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hz
    have hh := (mem_graph_eval h₁).trans (mem_graph_eval h₂).symm
    rw [mem_roots hn, IsRoot.def, eval_sub, sub_eq_zero]
    simpa [poly] using hh
  have hh := card_le_degree_of_subset_roots hsub
  rw [card_image_of_injOn hs] at hh
  exact hh.trans_lt ((natDegree_sub_le _ _).trans_lt
    (max_lt (low_degree _ hk) (low_degree _ hk)))

end Erdos749.Packets
