import Erdos749.LagoonCostScale

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Lagoon
open Trellis (Bound mixed mem_meet meet)
open Coral
open Real (exp log)


variable {a b c d i j k l m n p r s t u v w B D E K L P Q T R M N : ℕ}

open Reef
variable {X U : Finset ℕ} {I J : Type} [Fintype I] [Fintype J] [NeZero N]
    {b B : ℝ} {C : ℕ}

def dock (U : Finset ℕ) (F : Finset (ZMod N)) (u : ZMod N) :=
  stack N (repsNat (Harbor.slide F u)) U

def score (R : ℕ) (X U : Finset ℕ) (F : I → Finset (ZMod N))
    (p : I → ℕ) (u : I → ZMod N) :=
  ∑ i, (receipts (R*R) X (dock U (F i) (u i)) (p i)).card

def turnback (R : ℕ) (p : I → ℕ) (u : I → ZMod N) (e : Bool) (i : I) :
    Request (∅ : Finset (Finset (ZMod N))) :=
  .later ((p i)%(R*R) + if e then R*R else 0) (u i)

lemma unpack (h : Flight m N R v w d j X U) (F : I → Finset (ZMod N))
    (p : I → ℕ) (u : I → ZMod N) :
    score R X U F p u ≤ charge X U F (turnback R p u false) +
      charge X U F (turnback R p u true) := by
  rw [score,charge,charge,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  simpa only [dock,turnback,Request.test,Bool.false_eq_true,↓reduceIte,add_zero] using
    unwrap h.terminal (h.fits (repsNat_sits (Harbor.slide (F i) (u i)))) (p i)

omit [NeZero N] in
lemma fee (p : I → ℕ) (u : I → ZMod N) (e : Bool) :
    tab m d j (turnback R p u e) = Fintype.card I * due m d j := by
  simp [tab,turnback,Request.bill]

/-- At the last step *all* contacts are charged together, with a
bonus for every unused bit. The displacements may depend on the target. -/
theorem Arsenal.terminal [Nonempty I] (a : Arsenal P C b B) (h : Flight m N R v w d j X U)
    (hi : (Fintype.card I*2^(j+8))^2 ≤ m)
    (hj : Fintype.card J ≤ 2^m) (p : J → ZMod (R*R) → I → ℕ)
    (u : J → ZMod (R*R) → I → ZMod N) :
    ∃ F : I → Finset (ZMod N), Cargo N m P C F ∧ ∀ x z,
      (log m + saving m d) * score R X U F (p x z) (u x z) ≤ 256*(8*b+2*B)*m := by
  let : NeZero R := ⟨h.rv.1.ne'⟩
  let D := (Fintype.card I:ℝ) * due m d j
  have hd : 0 < D := mul_pos (by positivity) (due_pos ..)
  let Q := J × ZMod (R*R) × Bool
  let req := fun q : Q => turnback R (p q.1 q.2.1) (u q.1 q.2.1) q.2.2
  obtain ⟨F,hF,hg⟩ := a.order h (A:=∅) (by simp) (by simp) req (fun _ => D)
    (fun _ => hd) (fun _ => (fee ..).le)
  have he : D * 2^(saving m d) ≤ Real.sqrt m := by
    apply (show D * 2^(saving m d) ≤ Fintype.card I * (2:ℝ)^(j+8) by
      unfold D; rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (due_scaled ..) (by positivity)).trans
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast hi
  have hm := h.large
  obtain ⟨hd',hs⟩ := savings (by omega) hd he
  have hv : R ≤ N := by
    conv_rhs => rw [h.width]
    exact Nat.le_mul_of_pos_right _ h.rv.2
  have hk := profiles (by omega) hj (hv.trans h.ceil)
  have hp := a.bpos
  have hB := a.Bpos
  refine ⟨F,hF,?_⟩
  intro x z
  have bound (e : Bool) :
      Beacon.tilt m D * charge X U F (turnback R (p x z) (u x z) e) ≤
        64*(b*(8*m)+B*(m+m)) :=
    (hg (x,z,e)).trans (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left hk hp.le) (mul_le_mul_of_nonneg_left (add_le_add_right hd' _) hB.le))
      (by norm_num))
  calc
    _ ≤ (2*Beacon.tilt m D) * ((charge X U F (turnback R (p x z) (u x z) false) : ℝ)
        + charge X U F (turnback R (p x z) (u x z) true)) := by
      apply mul_le_mul hs _ (by positivity) (mul_nonneg (by norm_num) (Beacon.tilt_pos _ hd).le)
      exact_mod_cast unpack h F (p x z) (u x z)
    _ ≤ _ := by linarith only [bound false,bound true]

end Erdos749.Lagoon
