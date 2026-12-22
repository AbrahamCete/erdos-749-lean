import Erdos749.CoralFocus

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

open Polynomial Orchard

namespace Pace

variable (q : Pace)

def orbitals (d : ℕ) (x : S) : Finset S :=
  (range d).image (fun j => q.turn j x)

lemma orbital_size (d : ℕ) (x : S) : (q.orbitals d x).card ≤ d :=
  card_image_le.trans (card_range _).le

lemma orbital_in {x : S} {k : ℕ} (h : k < d) :
    q.turn k x ∈ q.orbitals d x := mem_image.mpr ⟨k,mem_range.mpr h,rfl⟩

def clear (L : Subfield S) (x : S) := ∀ j, q.turn j x ∈ L

lemma clear.mem {L : Subfield S} {q : Pace} {x : S} (h : q.clear L x) : x ∈ L := by
  simpa only [turn_zero] using h 0

lemma clear.seen {L : Subfield S} {q : Pace} {x : S} (h : q.clear L x) :
    q.seen d L x := fun i _ => h i

lemma clear_of {L : Subfield S} (hd : 0 < d) {x : S} (hx : x ∈ q.field d)
    (h : ∀ a ∈ q.orbitals d x, a ∈ L) : q.clear L x := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i < d
    · exact h _ (q.orbital_in hi)
    · rw [← Nat.sub_add_cancel (Nat.le_of_not_gt hi), q.turn_add, q.mem.mp hx]
      exact ih _ (by omega)

lemma clear.div {L : Subfield S} {q : Pace} {x y : S}
    (h : q.clear L x) (g : q.clear L y) : q.clear L (x/y) := by
  intro j; rw [map_div₀]; exact L.div_mem (h j) (g j)

lemma clear.sub {L : Subfield S} {q : Pace} {x y : S}
    (h : q.clear L x) (g : q.clear L y) : q.clear L (x-y) := by
  intro j; rw [map_sub]; exact L.sub_mem (h j) (g j)

/-- Evaluate an integer polynomial in the Frobenius, multiplicatively. -/
def action (P : ℤ[X]) (x : S) :=
  ∏ i ∈ range (P.natDegree+1), (q.turn i x) ^ P.coeff i

lemma action_clear {L : Subfield S} (P : ℤ[X]) {x : S}
    (h : q.clear L x) : q.clear L (q.action P x) := by
  intro j
  unfold action
  rw [map_prod]
  apply L.prod_mem; intro k _
  rw [map_zpow₀,← q.turn_add]
  exact L.zpow_mem (h _) _

lemma action_ne (P : ℤ[X]) {x : S} (hx : x ≠ 0) : q.action P x ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ (((_root_.map_ne_zero _).mpr hx))

lemma action_mul (P : ℤ[X]) (x y : S) :
    q.action P (x*y) = q.action P x * q.action P y := by
  simp only [action,map_mul,mul_zpow,Finset.prod_mul_distrib]

/-- A fixed image under a monic polynomial of degree D leaves at most D
conjugates to specify, even in arbitrarily large extension degree. -/
theorem resume {L : Subfield S} {P : ℤ[X]} (hp : P.Monic) {x : S} (hx : x ≠ 0)
    (h : q.clear L (q.action P x)) (hraw : ∀ a ∈ q.orbitals P.natDegree x, a ∈ L) :
    q.clear L x := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < P.natDegree
    · exact hraw _ (q.orbital_in hj)
    let k := j - P.natDegree
    have H := h k
    unfold action at H
    rw [prod_range_succ,hp.coeff_natDegree,zpow_one,map_mul,← q.turn_add,
      show k + P.natDegree = j by unfold k; omega] at H
    let a := q.turn k (∏ i ∈ range P.natDegree, q.turn i x ^ P.coeff i)
    have ha : a ∈ L := by
      unfold a
      rw [map_prod]
      apply L.prod_mem; intro i hi
      rw [map_zpow₀,← q.turn_add]
      exact L.zpow_mem (ih _ (by have := mem_range.mp hi; unfold k; omega)) _
    have hn : a ≠ 0 := (_root_.map_ne_zero (q.turn k)).mpr
      (prod_ne_zero_iff.mpr fun _ _ => zpow_ne_zero _ (((_root_.map_ne_zero _).mpr hx)))
    change a * q.turn j x ∈ L at H
    simpa only [mul_div_cancel_left₀ _ hn] using L.div_mem H ha

end Pace

end Erdos749.Coral
