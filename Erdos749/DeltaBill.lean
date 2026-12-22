import Erdos749.DeltaStack

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Delta
open Orchard
open Trellis (mixed Bound meet mem_meet)
open Page (Covers)

variable {p n m q k d r i j N M : ℕ} [Fact p.Prime]

/-! Depth d does not have to cost a fixed volume loss per
strip. The characteristic, and hence the cap, may depend on the
target tolerance, but not on the scale n. -/

variable {a b h : ℕ}

omit [Fact p.Prime] in
lemma backing (hd : d ≤ p) : (p-d)*p^d ≤ p*(p-1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,pow_succ,← mul_assoc p]
    have hx : (p-(d+1))*p ≤ (p-d)*(p-1) := by
      have hh := Nat.sub_add_cancel (by omega : 1 ≤ p)
      have hi := Nat.sub_add_cancel hd
      have hj := Nat.sub_add_cancel (by omega : d ≤ p)
      nlinarith
    calc
      _ = ((p-(d+1))*p)*p^d := by ring
      _ ≤ ((p-d)*(p-1))*p^d := Nat.mul_le_mul_right _ hx
      _ = ((p-d)*p^d)*(p-1) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (ih (by omega))

omit [Fact p.Prime] in
lemma discount (hp : 0 < p) (hd : d*(h+1) ≤ p) :
    h*p^d ≤ (h+1)*(p-1)^d := by
  have hh : d ≤ p := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ hp
  have hb : p*h ≤ (h+1)*(p-d) := by nlinarith [Nat.sub_add_cancel hh]
  calc
    _ = p*h*p^d := by ring
    _ ≤ (h+1)*(p-d)*p^d := Nat.mul_le_mul_right _ hb
    _ = (h+1)*((p-d)*p^d) := by ring
    _ ≤ (h+1)*(p*(p-1)^d) := Nat.mul_le_mul_left _ (backing hh)
    _ = _ := by ring

omit [Fact p.Prime] in
lemma bill (hp : 2 ≤ p) (hd : d*(h+1) ≤ p) (ha : (p-1)*a ≤ p*q) :
    h*a^d ≤ (h+1)*q^d := by
  apply Nat.le_of_mul_le_mul_left _ (pow_pos (by omega : 0 < p-1) d)
  calc
    _ = h*((p-1)*a)^d := by rw [mul_pow]; ring
    _ ≤ h*(p*q)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha d)
    _ = (h*p^d)*q^d := by rw [mul_pow,mul_assoc]
    _ ≤ ((h+1)*(p-1)^d)*q^d := Nat.mul_le_mul_right _ (discount (by omega) hd)
    _ = _ := by ring

omit [Fact p.Prime] in
lemma bill_left (hp : 2 ≤ p) (hq : p ≤ q) (ha : a ≤ q+1) :
    (p-1)*a ≤ p*q := by
  refine (Nat.mul_le_mul_left _ ha).trans ?_
  nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p)]

omit [Fact p.Prime] in
lemma bill_right (hp : 2 ≤ p) (ha : a ≤ q+(q-1)/(p-1)) :
    (p-1)*a ≤ p*q := by
  refine (Nat.mul_le_mul_left _ ha).trans ?_
  rw [mul_add]
  nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ p),Nat.mul_div_le (q-1) (p-1),
    Nat.sub_le q 1]

theorem stack_bound [NeZero M] {D E : Finset (ZMod M)}
    (hk : Bound D E k) (f g : ∀ i : ℕ, ZMod (M^i) → ZMod M) (d : ℕ) :
    Bound (stack D f d) (stack E g d) (k^d) := by
  induction d with
  | zero =>
    rw [stack,stack]
    intro z
    have hs : meet ({0} : Finset (ZMod (M^0))) {0} z ⊆ {0} := fun _ h => (mem_meet.mp h).1
    exact (card_le_card hs).trans (by rw [card_singleton,pow_zero])
  | succ d ih =>
    rw [pow_succ k]
    change Bound (strip (stack D f d) D (f d)) (strip (stack E g d) E (g d)) _
    exact layer_bound ih (fun _ _ _ _ => slides_bound hk _ _)

lemma volume [NeZero M] {D E : Finset (ZMod M)} (h : Covers E D) :
    M ≤ D.card * E.card := by
  let pairs := E ×ˢ D
  have hs : univ ⊆ pairs.image (fun z => z.1+z.2) := by
    intro z _
    obtain ⟨x,hx,y,hy,he⟩ := h z
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,he⟩
  have hh := (card_le_card hs).trans card_image_le
  rwa [card_univ,ZMod.card,card_product,mul_comm] at hh

end Erdos749.Delta
