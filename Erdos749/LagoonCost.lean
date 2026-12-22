import Erdos749.LagoonMenu

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Lagoon
open Trellis (Bound mixed mem_meet meet)
open Coral
open Real (exp log)


variable {a b c d i j k l m n p r s t u v w B D E K L P Q T R M N : ℕ}

open Reef
open Trellis (Sized demand Light)
variable {X U : Finset ℕ} {Ω : Type} [Fintype Ω] {b B : ℝ} {f : Ω → Finset (ZMod N)}

def due (m d j : ℕ) :=
  max (1/(2:ℝ)^(m/5000)) (2^(j+8)/(2:ℝ)^d)

lemma due_pos (m d j : ℕ) : 0 < due m d j :=
  lt_of_lt_of_le (by positivity) (le_max_left ..)

namespace Flight

variable (h : Flight m N R v w d j X U)
include h

lemma dues (t : ℕ) : demand m (view N X U t) ≤ due m d j := by
  refine max_le_max le_rfl ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_comm ((2:ℝ)^(j+8)),←pow_add]
  exact_mod_cast h.size t

lemma fits {Y : Finset ℕ} (hy : Sits N Y) : Sits (R*R) (stack N Y U) :=
  fun _ hz => (stack_sits hy h.top _ hz).trans_le h.inside

lemma ending {Y : Finset ℕ} (hy : Sits N Y) (ht : 2*R*R ≤ t) :
    found X (stack N Y U) t = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hl,y,hr,rfl⟩ := mem_found.mp hx
  have := h.terminal x hl
  have := h.fits hy y hr
  rw [mul_assoc] at ht
  omega

lemma contact [NeZero N] (t : ℕ) (u : Finset (ZMod N)) :
    (found X (stack N (repsNat u) U) t).card ≤ mixed (view N X U (t/N)) u t * 64 :=
  screen h.flat ⟨v,h.width⟩ (repsNat_sits _) (fun _ hx => repsNat_cast hx)

lemma relaxed [NeZero N] [Nonempty Ω] (hb : 0 < b) (hB : 0 < B)
    (hu : Beacon.Meter m f (tickets N R X U) b B) (t : ℕ) :
    Light (fun z => ((found X (stack N (repsNat (f z)) U) t).card : ℝ))
      (64*b) (64*(B*due m d j)) := by
  by_cases ht : t < 2*R*R
  · have H := (hu _ (member ht) t).weaken hb (mul_le_mul_of_nonneg_left (h.dues _) hB.le)
    intro θ hθ
    refine le_trans (Trellis.avg_le (g := fun z => exp (θ *
      mixed (view N X U (t/N)) (f z) t / b)) ?_) ?_
    · intro z
      apply Real.exp_le_exp.mpr
      rw [div_le_div_iff₀ (by positivity) hb]
      have he := Nat.cast_le (α := ℝ) |>.mpr (h.contact t (f z))
      rw [Nat.cast_mul,Nat.cast_ofNat] at he
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hθ) hb.le).trans_eq
        (by ring)
    exact (H θ hθ).trans_eq (by congr 1; field_simp)
  intro θ hθ
  have he : 0 ≤ (exp θ-1) * (64 * (B * due m d j)) / (64*b) :=
    div_nonneg (mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hθ))
      (mul_nonneg (by norm_num) (mul_nonneg hB.le (due_pos ..).le))) (by positivity)
  have ht' := not_lt.mp ht
  simp only [h.ending (repsNat_sits _) ht',card_empty,Nat.cast_zero,mul_zero,zero_div,
    Real.exp_zero]
  exact (Finset.expect_le univ_nonempty (fun _ _ => le_rfl)).trans (Real.one_le_exp_iff.mpr he)

end Flight

end Erdos749.Lagoon
