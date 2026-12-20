import Erdos749.OrchardGrant
import Erdos749.CascadeCompact

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t : Tape p}
variable {τ σ : Tape p → Tape p}
variable {V : Finset (Tape p)}
variable {U : Finset (Stage c)} {f : Route c p} {e : ℕ}

def ink (x y : Tape p) : Cascade.Word := fun i => (x i).val + 2 * p * (y i).val
def depth (e : ℕ) := 2 * e + 4
def bits (e : ℕ) := 2 * e + 8
def publish (e n : ℕ) (x y : Tape p) := Cascade.number
  (0 : Cascade.Row (Cascade.ambient (depth e))) n (ink x y)

lemma ink_bound (hp : p ≤ 2 ^ (e + 2)) (x y : Tape p) (i : ℕ) :
    ink x y i < Cascade.ambient (depth e) := by
  apply lt_of_le_of_lt _ (Cascade.ambient_bounds _).2.1
  have hh : 2 * p ^ 2 ≤ 2 * 2 ^ depth e := by
    have he := Nat.pow_le_pow_left hp 2
    rw [← pow_mul, show (e + 2) * 2 = depth e by unfold depth; omega] at he
    exact Nat.mul_le_mul_left 2 he
  apply le_trans _ hh
  have hx := (x i).val_lt
  have hy := (y i).val_lt
  unfold ink
  nlinarith [Nat.mul_le_mul_left p hy]

omit [Fact p.Prime] in
lemma publish_lt (e n : ℕ) (x y : Tape p) : publish e n x y < 2 ^ (bits e * n) := by
  rw [pow_mul]
  exact Cascade.number_lt _ _ _

lemma digit_ink (hp : p ≤ 2 ^ (e + 2)) (x y : Tape p) {n : ℕ}
    (hx : x ∈ words p n) (hy : y ∈ words p n) (i : ℕ) :
    Cascade.digit (0 : Cascade.Row (Cascade.ambient (depth e))) n (ink x y) i =
      (if i < n then Cascade.ambient (depth e) else 0) + ink x y i := by
  by_cases hi : i < n
  · simp [Cascade.digit, Cascade.shear, hi, ZMod.val_natCast_of_lt (ink_bound hp x y i)]
  have he := le_of_not_gt hi
  simp [Cascade.digit, hi, ink, in_words.mp hx i he, in_words.mp hy i he]

lemma atom_sum {x y u v s t a b : ZMod p}
    (h : x.val + 2 * p * y.val + (u.val + 2 * p * v.val) =
      s.val + 2 * p * t.val + (a.val + 2 * p * b.val)) : x + u = s + a ∧ y + v = t + b := by
  have hp := (Fact.out : p.Prime).pos
  have hx := x.val_lt
  have hu := u.val_lt
  have hs := s.val_lt
  have ha := a.val_lt
  have hh : x.val + u.val + 2 * p * (y.val + v.val) =
      s.val + a.val + 2 * p * (t.val + b.val) := by linarith
  have he := congrArg (· / (2 * p)) hh
  simp only [Nat.add_mul_div_left _ _ (by omega : 0 < 2 * p),
    Nat.div_eq_of_lt (show x.val + u.val < 2 * p by omega),
    Nat.div_eq_of_lt (show s.val + a.val < 2 * p by omega), zero_add] at he
  rw [he] at hh
  have he' := Nat.add_right_cancel hh
  exact ⟨by simpa using congrArg (Nat.cast : ℕ → ZMod p) he',
    by simpa using congrArg (Nat.cast : ℕ → ZMod p) he⟩

lemma read_sums (hp : p ≤ 2 ^ (e + 2)) {m n : ℕ} {a b d w z : Tape p}
    (hx : x ∈ words p m) (ha : a ∈ words p m)
    (hy : y ∈ words p n) (hb : b ∈ words p n)
    (hs : t ∈ words p m) (hd : d ∈ words p m)
    (hv : z ∈ words p n) (hw : w ∈ words p n)
    (he : publish e m x a + publish e n y b = publish e m t d + publish e n z w) :
    x + y = t + z ∧ a + b = d + w := by
  have hh (i : ℕ) : x i + y i = t i + z i ∧ a i + b i = d i + w i := by
    have eq := Cascade.sum_digits he i
    rw [digit_ink hp _ _ hx ha, digit_ink hp _ _ hy hb, digit_ink hp _ _ hs hd,
      digit_ink hp _ _ hv hw] at eq
    apply atom_sum
    unfold ink at eq
    omega
  exact ⟨funext (fun i => (hh i).1), funext (fun i => (hh i).2)⟩

end Erdos749.Orchard
