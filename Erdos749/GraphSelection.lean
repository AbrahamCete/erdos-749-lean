import Erdos749.Average

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Packets

variable {p k : ℕ} [Fact p.Prime]

/-!
Choose a packet with both low mixed multiplicity and substantial sumset.
The old set is arbitrary: it need not have sparse short intervals.
-/

lemma coeff_card (p k : ℕ) [Fact p.Prime] :
    (Finset.univ : Finset (Coeff p k)).card = p^k := by
  simp [Coeff, ZMod.card]

lemma choose_coeff {D : Finset ℕ} (hD : D ⊆ range (p^2)) (hk : 0 < k)
    (hs : 4*p^2 * D.card.choose k < p^k) :
    ∃ c : Coeff p k, 2 * (univ.filter (fun a : ZMod p => c ∈ bad D k a)).card < p := by
  by_contra! h
  have hh := sum_le_sum (s := univ) (fun c _ => h c)
  rw [sum_const, smul_eq_mul, coeff_card] at hh
  simp only [← Finset.mul_sum, card_filter] at hh
  rw [sum_comm] at hh
  have hb (a : ZMod p) : ∑ c : Coeff p k, (if c ∈ bad D k a then (1:ℕ) else 0) ≤
      2*p^2 * D.card.choose k := by
    rw [← card_filter, show univ.filter (fun c => c ∈ bad D k a) = bad D k a by ext; simp]
    exact bad_bound hD hk a
  have hu := sum_le_sum (s := univ) (fun a _ => hb a)
  rw [sum_const, smul_eq_mul, card_univ, ZMod.card] at hu
  have hl := Nat.mul_lt_mul_of_pos_right hs (Fact.out (p := p.Prime)).pos
  linarith only [hh,hu,hl]

lemma choose_shear {D : Finset ℕ} (hp : 2 < p) (c : Coeff p k)
    (hc : 2 * (univ.filter (fun a : ZMod p => c ∈ bad D k a)).card < p) :
    ∃ a : ZMod p, c ∉ bad D k a ∧ gross (graph (poly c a)) ≤ 6*p^2 := by
  let G := univ.filter (fun a : ZMod p => c ∉ bad D k a)
  have he : (univ.filter (fun a : ZMod p => c ∈ bad D k a)).card + G.card = p := by
    exact (card_filter_add_card_filter_not _).trans (card_univ.trans (ZMod.card p))
  have hh : p < 2*G.card := by omega
  by_contra! h
  have hl : ∑ _ ∈ G, 6*p^2 ≤ ∑ a ∈ G, gross (graph (poly c a)) :=
    sum_le_sum fun a ha => (h a (mem_filter.mp ha).2).le
  rw [sum_const, smul_eq_mul] at hl
  have hu := hl.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ G)
    (fun _ _ _ => Nat.zero_le _)).trans (shear_average hp c))
  linarith only [hu, Nat.mul_lt_mul_of_pos_right hh (show 0 < p^2 by positivity)]

/-- An interpolation-and-averaging packet, with a linear self bound
and a linear mixed bound. The support constant does not depend on k. -/
theorem graph_selection {D : Finset ℕ} (hD : D ⊆ range (p^2)) (hp : 2 < p) (hk : 2 < k)
    (he : Even k) (hs : 4*p^2 * D.card.choose k < p^k) :
    ∃ S : Finset ℕ, S ⊆ range (p^2) ∧ S.card = p ∧
      (∀ n, ways S S n ≤ 2*k) ∧ (∀ n, ways D S n < k) ∧
      p^2 ≤ 6 * (support S).card := by
  obtain ⟨c,hc⟩ := choose_coeff hD (by omega) hs
  obtain ⟨a,ha,hg⟩ := choose_shear hp c hc
  refine ⟨graph (poly c a),graph_range _,graph_card _,graph_self c a hk he hp,?_,?_⟩
  · intro n
    exact not_le.mp (fun h => ha (mem_filter.mpr ⟨mem_univ _,n,h⟩))
  · have hh := (gross_support _).trans (Nat.mul_le_mul_left _ hg)
    rw [graph_card] at hh
    apply le_of_mul_le_mul_right _ (show 0 < p^2 by positivity)
    linarith only [hh]

end Erdos749.Packets
