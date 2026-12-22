import Erdos749.FaultCross

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Fault
open Packets

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V : Finset ℕ}
/-- A chain of additive projections. At level i the hidden palette has
at most 4^(2^i) values. One can hide arbitrary groups of binary digits
in any order. Labels need only agree on actual points of F. -/
structure Tower (F : Finset ℕ) where
  read : ℕ → ℕ → ℕ
  hide : ∀ i, ∃ Y, Palette F (read i) Y ∧ Y.card ≤ 4^(2^i)
  link : ∀ {i j}, j ≤ i → ∀ {x y}, x ∈ F → y ∈ F →
    read j x = read j y → read i x = read i y

variable {P X Y : Finset ℕ} {f g : ℕ → ℕ} {W : Tower F}

def cell (W : Tower F) (i x : ℕ) := row F (W.read i) x
def grade (W : Tower F) (i x : ℕ) := rank (cell W i x)
def volume (W : Tower F) (i x : ℕ) := (cell W i x).card
def bits (W : Tower F) (i x : ℕ) := Nat.log 2 (volume W i x)

lemma grade_bound (h : height F ≤ C) (W : Tower F) (i x : ℕ) :
    grade W i x ≤ Nat.log 2 C :=
  Nat.log_mono_right (b:=2) ((height_mono (row_sub F (W.read i) x)).trans h)

lemma volume_pos (W : Tower F) (i : ℕ) (hx : x ∈ F) : 0 < volume W i x :=
  card_pos.mpr ⟨x,row_self hx⟩

lemma volume_max (W : Tower F) (i x : ℕ) : volume W i x ≤ 4^(2^i) := by
  obtain ⟨Y,hy,hu⟩ := W.hide i
  exact (hy.row_size x).trans hu

lemma bits_max (W : Tower F) (i x : ℕ) : bits W i x ≤ 2*2^i := by
  refine (Nat.log_mono_right (b:=2) (volume_max W i x)).trans_eq ?_
  rw [show 4=2^2 by rfl,← pow_mul,Nat.log_pow (by decide)]

lemma nest (W : Tower F) (h : j ≤ i) (hx : x ∈ F) :
    cell W j x ⊆ cell W i x := by
  intro y hy
  obtain ⟨hy,he⟩ := row_mem.mp hy
  exact row_mem.mpr ⟨hy,W.link h hy hx he⟩

lemma child_eq (W : Tower F) (h : j ≤ i) (hx : x ∈ F)
    (he : W.read i x = a) :
    row (F.filter (fun y => W.read i y = a)) (W.read j) x = cell W j x := by
  ext y
  rw [cell,row_mem,row_mem,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun hh => ⟨⟨hh.1,(W.link h hh.1 hx hh.2).trans he⟩,hh.2⟩⟩

def toll (C j : ℕ) := 2*(2*C+1)*2^j

lemma toll_quote (h : height F ≤ C) (ha : P ⊆ F) (W : Tower F) (j : ℕ)
    (hx : X ⊆ P) (hs : ∀ x ∈ X, rank (row P (W.read j) x) = rank P) :
    X.card ≤ 2^toll C j := by
  rcases X.eq_empty_or_nonempty with hX|⟨x,hx'⟩
  · rw [hX,card_empty]; exact Nat.zero_le _
  obtain ⟨Y,hy,hu⟩ := W.hide j
  have hb : 2^rank P ≤ C :=
    (rank_lower (hx hx')).trans ((height_mono ha).trans h)
  refine (dictionary (hy.subset ha) hx (rank_upper P) ?_).trans ?_
  · intro y hy'
    rw [← hs y hy']
    exact rank_lower (row_self (hx hy'))
  refine (Nat.pow_le_pow_left hu _).trans ?_
  rw [show 4=2^2 by rfl,← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  rw [toll,mul_assoc,mul_comm (2^j),← mul_assoc]
  conv_rhs => rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

end Erdos749.Fault
