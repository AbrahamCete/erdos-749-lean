import Erdos749.TrapWarehouse

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

/-! Common Sidon addressing for any family of finite templates. -/

namespace Layout
variable {P : Finset (Finset ℕ)}

def limit (P : Finset (Finset ℕ)) := P.card+1

abbrev Item (P : Finset (Finset ℕ)) := ↥P

def serial (T : Item P) := ((Fintype.equivFin (Item P)) T).val+1

def index : Option (Item P) → ℕ
  | none => 0
  | some T => serial T

def tag (i : Option (Item P)) := address (limit P) (index i)

def start (H : ℕ) (i : Option (Item P)) := (2*H + 1)*tag i

lemma index_lt (i : Option (Item P)) : index i < limit P := by
  cases i with
  | none => exact Nat.succ_pos _
  | some T =>
    unfold limit index serial
    exact Nat.succ_lt_succ (by simpa only [Item,Fintype.card_coe] using
      ((Fintype.equivFin (Item P)) T).isLt)

lemma index_inj : Function.Injective (index (P := P)) := by
  intro i j h
  cases i <;> cases j <;> simp only [index,serial,Nat.succ.injEq,Option.some.injEq] at *
  · omega
  · omega
  · exact (Fintype.equivFin _).injective (Fin.ext h)

lemma tag_inj : Function.Injective (tag (P := P)) := by
  intro i j h
  have hh : index i < 2*limit P := by have := index_lt i; omega
  have ht : index j < 2*limit P := by have := index_lt j; omega
  have hu := congrArg (· % (2*limit P)) h
  simp only [tag,address,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hh,Nat.mod_eq_of_lt ht] at hu
  exact index_inj hu

lemma tag_unique (P : Finset (Finset ℕ)) : unique (tag (P := P)) := by
  intro x y z w h
  rcases address_sidon (index_lt x) (index_lt y) (index_lt z) (index_lt w) h with he|he
  · have hh := index_inj he
    subst z
    exact Or.inl ⟨rfl,tag_inj (Nat.add_left_cancel h)⟩
  · have hh := index_inj he
    subst w
    rw [add_comm (tag z)] at h
    exact Or.inr ⟨rfl,tag_inj (Nat.add_left_cancel h)⟩

lemma tag_le (i : Option (Item P)) : tag i ≤ 3*(limit P)^3 := by
  have hi := (index_lt i).le
  have ht : limit P ≤ (limit P)^3 := Nat.le_self_pow (by decide) _
  calc
    _ ≤ limit P + 2*limit P*(limit P)^2 :=
      Nat.add_le_add hi (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hi _))
    _ ≤ _ := by linarith

lemma start_large (H : ℕ) (T : Item P) : 2*H < start H (some T) := by
  have hh : 0 < tag (some T) := by unfold tag address index serial; positivity
  exact Nat.le_mul_of_pos_right _ hh

lemma bound {C : ℕ} (hw : 0 < H) (h : limit P ≤ C) (i : Option (Item P)) :
    start H i + H < 16 * H * C^3 := by
  have hc : 0 < C := (Nat.succ_pos _).trans_le h
  have hh : H ≤ H * C^3 := Nat.le_mul_of_pos_right _ (by positivity)
  have ht : tag i ≤ 3*C^3 := (tag_le i).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))
  have hg : start H i ≤ 3*H * (3*C^3) :=
    Nat.mul_le_mul (by omega : 2*H + 1 ≤ 3*H) ht
  linarith

end Layout

end Erdos749.Trap
