import Erdos749.SoundHorizon

/-! Selection against all previously fixed blocks. The future choices
are made only after the actual earlier pages have been specified. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}

namespace Key


def debt (c : ℕ) := 2 * (1+c*65*112)
def due (V V' : Key e R) (c : ℕ) := debt c * scale e / V.tax V'

lemma tax_pos (V V' : Key e R) : 0 < V.tax V' := by
  have := tax_large V V'
  have hp : 0 < amp e := Nat.two_pow_pos _
  omega

lemma payable {m : ℕ} (hn : n ≤ 2^(497*e+1))
    (h : V.tilt V' * m ≤ 1 + ↑(c*65) * Real.log (Fintype.card (Context V' n))) :
    m ≤ V.due V' c := by
  rw [due,Nat.le_div_iff_mul_le (tax_pos ..)]
  have he : (1:ℝ) ≤ scale e := by exact_mod_cast (Nat.one_le_two_pow (n:=1002*e))
  have hh : ((m : ℝ) * V.tax V') * (1/2) ≤ V.tilt V' * m := by
    rw [tilt,mul_right_comm (V.tax V' : ℝ),mul_comm (V.tax V' : ℝ) m]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9]) (by positivity)
  have hc := hh.trans (h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (context_log V' hn) (Nat.cast_nonneg _)) 1))
  have hm : (m:ℝ) * V.tax V' ≤ (debt c:ℝ)*scale e := by
    unfold debt
    push_cast at hc ⊢
    linarith
  exact_mod_cast hm

def Paid (V V' : Key e R) (A : Finset (ZMod R)) (σ τ : ℕ → ZMod R)
    (S : WordSet (Tags e)) (c : ℕ) :=
  ∀ u w, V'.Slot u w → ∀ t,
    Costs (PairAt (V'.shell A τ S u w) (V.older V' A σ S) t) (V.due V' c)

def extendShift (V : Key e R) (f : Fin V.B.n → ZMod R) (p : ℕ) :=
  f ⟨p%V.B.n,Nat.mod_lt _ V.B.pos⟩

lemma restricted (V : Key e R) (f : Fin V.B.n → ZMod R) :
    V.restrictShift (V.extendShift f) = f := by
  funext p
  exact congrArg f (Fin.ext (Nat.mod_eq_of_lt p.isLt))

theorem payment [Fact R.Prime] (s' : V'.Drawn S)
    (hA : Ballast e R c A) (hc : 0 < c) (he : 340*c ≤ 2^e)
    (hn : n ≤ 2^(497*e+1)) (W : Fin n → Key e R) (s : ∀ i, (W i).Drawn S)
    (g : ∀ i, (W i).Path V') (σ : Fin n → ℕ → ZMod R) :
    ∃ τ : ℕ → ZMod R, ∀ i, (W i).Paid V' A (σ i) τ S c := by
  let T (k : Context V' n) := (W k.1).ledger V' A (σ k.1) S k.2.1.val k.2.2.val
  let height (k : Context V' n) := (W k.1).tilt V'
  obtain ⟨f,hf⟩ := shelter T (fun k => k.2.2.val) Fin.val
    V'.regular.symm V'.B.pos hA.cap hc (by decide : 0 < 65)
    (fun k => trace_group (g k.1) _ _ _ _ _) height
    (fun k => tilt_nonneg _ _) (by
      rintro ⟨i,⟨u,hu⟩,t⟩
      obtain ⟨hu,hu'⟩ := mem_Icc.mp hu
      exact ⟨_,_,Nat.two_pow_pos _,ledger_fee (s i) s' (g i) hA _ _ hu hu',
        tilt_cost _ _ he⟩)
  refine ⟨V'.extendShift f,?_⟩
  intro i u w hu t
  by_cases ht : t < horizon e
  · apply (expense hu (W i) A (σ i) _ S t).weaken
    rw [restricted]
    exact payable hn (hf (i,⟨u,mem_Icc.mpr ⟨hu.start,hu.high⟩⟩,⟨t,ht⟩))
  · intro U hU
    have hh : U = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨hx,y,hy,rfl⟩ := hU x hx
      exact ht (time_limit (g i) hA hu hx hy)
    simp [hh]

end Key

end Erdos749.Sound
