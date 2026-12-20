import Erdos749.OrchardCharge

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t : Tape p}

namespace Stage

def sign (S : Stage c) (p : ℕ) := (S.label : ZMod p)

def Tagged (S : Stage c) (x : Tape p) : Prop := ∀ l ∈ S.front, x l.a = S.sign p

def valid (S : Stage c) (X : Finset (Tape p)) : Finset (Tape p) :=
  (words p S.n).filter fun x => S.Tagged x ∧ S.tip.take x ∈ X

lemma valid_mem : x ∈ S.valid X ↔ x ∈ words p S.n ∧ S.Tagged x ∧ S.tip.take x ∈ X :=
  mem_filter

def free (S : Stage c) := range S.f \ S.front.image Leaf.a

lemma free_mem : i ∈ S.free ↔ i < S.f ∧ i ∉ S.front.image Leaf.a := by
  simp [free]

def fillWord (S : Stage c) (w : ℕ → ZMod p) (x : Tape p) : Tape p :=
  fun i => if i < S.f then (if i ∈ S.free then w i else S.sign p) else x (i - S.f)

lemma fill_tip (S : Stage c) (w : ℕ → ZMod p) (hx : x ∈ words p S.t) :
    S.tip.take (S.fillWord w x) = x := by
  apply word_ext (S.tip.mem _) hx
  intro i hi
  rw [Leaf.take_at _ _ hi]
  simp [tip, fillWord]

lemma fill_valid (S : Stage c) (hx : X ⊆ words p S.t) (w : ℕ → ZMod p) (h : x ∈ X) :
    S.fillWord w x ∈ S.valid X := by
  refine valid_mem.mpr ⟨?_, ?_, by rwa [fill_tip S w (hx h)]⟩
  · rw [in_words]
    intro i hi
    have hh := S.fn.trans hi
    rw [fillWord, ite_eq_right_iff.mpr] <;> try exact fun h => (h.not_ge hh).elim
    apply in_words.mp (hx h)
    unfold n at hi
    omega
  · intro l hl
    have h' := (in_front.mp hl).1
    have he : l.a < S.f := (Nat.lt_add_of_pos_right h'.bin.pos).trans_le h'.last
    have hh : l.a ∉ S.free := fun hh => (free_mem.mp hh).2 (mem_image_of_mem _ hl)
    simp [fillWord, he, hh]

lemma free_size (S : Stage c) : S.f ≤ S.free.card + (c.m + 6) := by
  have hh : S.front.image Leaf.a ⊆ range S.f := by
    intro i hi
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hi
    have he := (in_front.mp hl).1
    exact mem_range.mpr ((Nat.lt_add_of_pos_right he.bin.pos).trans_le he.last)
  rw [free, card_sdiff_of_subset hh, card_range]
  have h := (card_image_le (s := S.front) (f := Leaf.a)).trans S.front_small
  omega

lemma many (S : Stage c) (hx : X ⊆ words p S.t) :
    p ^ S.free.card * X.card ≤ (S.valid X).card := by
  let V := tables S.free (univ : Finset (ZMod p))
  have hv : V.card = p ^ S.free.card := by rw [show V = _ from rfl, tables_card, card_univ, ZMod.card]
  rw [← hv, ← card_product]
  apply card_le_card_of_injOn (fun a => S.fillWord a.1 a.2)
  · exact fun a ha => S.fill_valid hx _ (mem_product.mp ha).2
  rintro ⟨u, x⟩ hu ⟨v, y⟩ hv he
  change S.fillWord u x = S.fillWord v y at he
  obtain ⟨hu', hx'⟩ := mem_product.mp hu
  obtain ⟨hv', hy'⟩ := mem_product.mp hv
  apply Prod.ext
  · ext i
    by_cases h : i ∈ S.free
    · simpa only [fillWord, (free_mem.mp h).1, h, ↓reduceIte] using congrFun he i
    exact ((tables_mem.mp hu').2 _ h).trans ((tables_mem.mp hv').2 _ h).symm
  · exact (S.fill_tip u (hx hx')).symm.trans
      ((congrArg S.tip.take he).trans (S.fill_tip v (hx hy')))

theorem volume (hp : 2 ≤ p) (hx : Palette g S.d c.J S.t X) :
    p ^ S.n ≤ p ^ (S.d + (c.m + 8)) * (S.valid X).card := by
  rw [n, pow_add]
  calc
    _ ≤ p ^ (S.free.card + (c.m + 6)) * (2 * p ^ (S.d + 1) * X.card) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) S.free_size) hx.size
    _ ≤ p ^ (S.free.card + (c.m + 6)) * (p * p ^ (S.d + 1) * X.card) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hp))
    _ = p ^ (S.d + (c.m + 8)) * (p ^ S.free.card * X.card) := by
      rw [show S.d + (c.m + 8) = c.m + 6 + (1 + (S.d + 1)) by omega]
      simp only [pow_add, pow_one]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (S.many hx.live)

end Stage

omit [Fact p.Prime] in
lemma Near.signs (h : Near T S) (hp : 2 * c.M * c.J ≤ p) : T.sign p ≠ S.sign p := by
  intro he
  have hh := congrArg ZMod.val he
  rw [Stage.sign, Stage.sign, ZMod.val_natCast_of_lt (T.label_bound.trans_le hp),
    ZMod.val_natCast_of_lt (S.label_bound.trans_le hp)] at hh
  exact h.labels hh

end Erdos749.Orchard
