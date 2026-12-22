import Erdos749.CanyonOverflow

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Canyon
open Trellis Reef
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q R M N : ℕ}

/-- Track the cost of a long stack by two numbers: the number of free
turns, and the total width of exceptional panels. -/
structure Roll (J : Type) (P D d h : ℕ) extends Frame J P d h where
  turns : ℕ
  lost : ℕ
  eq : toll = 4^lost * bump D ^ turns

variable {I J : Type} [Fintype I] {q : ℝ}

def newRoll (J : Type) (D d h : ℕ) : Roll J 1 D d h :=
  ⟨blank J d h,0,0,by simp [blank,start]⟩

namespace Roll
variable [NeZero P] [NeZero R]

def next (F : Roll J P D d h) {u : ℕ} (hw : Window D d h)
    (V : J → Finset (ZMod R)) (hu : d ≤ u) (hv : u ≤ h) (hl : 16^u ≤ R)
    (hs : ∀ j, (V j).card ≤ D*4^u)
    (C : J → J → ℕ) (hc : ∀ j k, Bound (V j) (V k) (C j k)) :
    Roll J (P*R) D d h :=
  ⟨F.toFrame.add hw V hu hv hl hs C hc,F.turns+1,F.lost,by
    change bump D*F.toll = _
    rw [F.eq,pow_succ];ring⟩

def hold (F : Roll J P D d h) {u : ℕ} (V : J → Finset (ZMod R))
    (hl : 16^u ≤ R) (w : ZMod P → ZMod R)
    (C : J → J → ℕ) (hc : ∀ j k, Bound (V j) (V k) (C j k)) :
    Roll J (P*R) D d h :=
  ⟨F.toFrame.fix V hl w C hc,F.turns,F.lost+u,by
    change (4:ℝ)^u*F.toll = _
    rw [F.eq,pow_add];ring⟩

omit [NeZero P] in
lemma allowance (F : Roll J P D d h)
    (hc : 3*D+1 ≤ 2^k) (hq : (B+1:ℝ)*q ≤ 2^l)
    (hi : m+2*h+2*F.lost+k*F.turns+l ≤ F.width) :
    F.toll * baseCost q B h ≤ 2^(F.width-m) := by
  have hw : bump D ≤ 2^k := by unfold bump;exact_mod_cast hc
  rw [F.eq,baseCost]
  calc
    _ ≤ 4^F.lost * ((2:ℝ)^k)^F.turns * (2^l*4^h) := by
      have hh : 0 ≤ (4:ℝ)^F.lost * bump D ^ F.turns := by unfold bump;positivity
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq
        (by positivity : 0 ≤ (4:ℝ)^h)) hh).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by unfold bump; positivity) hw _)
          (by positivity)) (by positivity))
    _ ≤ _ := by
      rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,← pow_mul,← pow_mul,← pow_add,
        ← pow_add,← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)

variable [Fintype J]

/-- Every distant old grid is admissible, even if its layout was not
known at the time the new alphabets and cuts were specified. -/
theorem clearance (F : Roll J P D d h) (Y : I → Finset ℕ) (m : I → ℕ)
    (hY : ∀ i, Resident (2*m i) B (Y i))
    (hl : log ((Fintype.card I : ℝ)*Fintype.card J*P) ≤ q) (hq : 1 ≤ q)
    (hc : 3*D+1 ≤ 2^k) (hb : (B+1:ℝ)*q ≤ 2^l) :
    ∃ v : F.Code, ∀ i, m i + 2*h + 2*F.lost + k*F.turns + l ≤ F.width →
      ∀ j, Calm P (points (F.patch v j)) (Y i) (⌈4*q/d⌉₊+1) := by
  obtain ⟨v,hv⟩ := F.toFrame.avoid Y m hY hl hq
  exact ⟨v,fun i hi => hv i (by omega) (F.allowance hc hb hi)⟩

end Roll

end Erdos749.Canyon
