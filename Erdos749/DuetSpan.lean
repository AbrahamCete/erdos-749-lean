import Erdos749.DuetLoad

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Duet

namespace Cycle
variable {s : ℕ} (a : Cycle s) {t u v i j : ℕ}

lemma lap (j : ℕ) (i : Fin a.m) : ∃ n, j ≤ n ∧ n < j+a.m ∧ a.slot n = i := by
  have hp := Nat.mod_lt j a.pos
  have hi := i.isLt
  have hd : ∃ d < a.m, (j%a.m+d)%a.m = i := by
    rcases le_total (j%a.m) i.val with h|h
    · exact ⟨i.val-j%a.m,by omega,by rw [Nat.add_sub_of_le h,Nat.mod_eq_of_lt hi]⟩
    · by_cases he : j%a.m = i.val
      · exact ⟨0,a.pos,by rw [he,add_zero,Nat.mod_eq_of_lt hi]⟩
      exact ⟨i.val+a.m-j%a.m,by omega,by
        rw [Nat.add_sub_of_le (by omega : j%a.m ≤ i.val+a.m),
          Nat.add_mod_right,Nat.mod_eq_of_lt hi]⟩
  obtain ⟨d,hd,he⟩ := hd
  rw [Nat.mod_add_mod] at he
  exact ⟨j+d,by omega,by omega,Fin.ext he⟩

lemma bottom (ht : a.total ≤ t) (i : Fin a.m) : a.heft (a.burst t) ≤ a.level t i := by
  obtain ⟨n,hl,hr,rfl⟩ := a.lap (a.burst t) i
  apply (a.growing hl).trans
  rw [← a.head,← a.idle hl hr]
  exact a.mono (a.left ht) _

lemma ratio (t : ℕ) : t < ((s+2)*a.total+(s+1))*a.heft (a.burst t) := by
  have h := a.right t
  rw [a.advance] at h
  apply lt_of_lt_of_le h
  conv_rhs => rw [add_mul]
  apply Nat.add_le_add_right
  have hh : a.init (a.burst t % a.m) ≤ a.total :=
    a.toDial.before (Nat.mod_lt _ a.pos).le
  rw [startAt,heft,← mul_assoc]
  apply Nat.mul_le_mul_right
  have hv := a.live _ (Nat.mod_lt (a.burst t) a.pos)
  exact (by nlinarith : a.total+(s+1)*a.init (a.burst t%a.m) ≤ (s+2)*a.total).trans
    (Nat.le_mul_of_pos_right _ hv)

def region (v u : ℕ) :=
  (Ico (a.burst u) (a.burst v+1)).image a.slot

lemma frozen (h : u ≤ v) (hu : a.total ≤ u) {i : Fin a.m} (hi : i ∉ a.region v u) :
    a.level u i = a.level v i := by
  apply a.steady h
  intro t ht hv he
  rw [light,ite_eq_right (hu.trans ht).not_gt] at he
  exact hi (mem_image.mpr ⟨a.burst t,mem_Ico.mpr ⟨a.before ht,Nat.lt_succ_of_le (a.before hv.le)⟩,he⟩)

lemma collapsed (F : Finset ℕ) (u : ℕ) :
    ∑ i ∈ F.image a.slot, a.level u i ≤ ∑ j ∈ F, a.level u (a.slot j) := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert j F hj ih =>
    rw [image_insert,sum_insert hj]
    by_cases h : a.slot j ∈ F.image a.slot
    · rw [insert_eq_of_mem h]; omega
    rw [sum_insert h]; omega

def work (u v : ℕ) := ∑ j ∈ Ico (a.burst u) (a.burst v), a.heft j

lemma load_bound (h : u ≤ v) (hu : a.total ≤ u) :
    ∑ i ∈ a.region v u, a.level u i ≤ a.work u v + a.heft (a.burst v) + a.spent u := by
  have h' := a.before h
  have ht := a.spent_eq (a.left hu) (a.right u).le
  rw [a.head] at ht
  have hp := a.position hu
  apply (a.collapsed _ _).trans
  have he : a.work u v + a.heft (a.burst v) =
      ∑ j ∈ Ico (a.burst u) (a.burst v + 1), a.heft j :=
    (sum_Ico_succ_top h' _).symm
  rw [he,sum_eq_sum_Ico_succ_bot (show a.burst u < a.burst v+1 by omega),
    sum_eq_sum_Ico_succ_bot (show a.burst u < a.burst v+1 by omega)]
  have hh : ∑ j ∈ Ico (a.burst u + 1) (a.burst v + 1), a.level u (a.slot j) ≤
      ∑ j ∈ Ico (a.burst u + 1) (a.burst v + 1), a.heft j := by
    apply sum_le_sum
    intro j hj
    rw [← a.head]
    exact a.mono ((a.right u).le.trans (a.rise.monotone (mem_Ico.mp hj).1)) _
  omega

lemma elapsed (h : u ≤ v) (hu : a.total ≤ u) :
    u+(s+1)*a.work u v+a.spent v = v+a.spent u := by
  have ht (i j : ℕ) (h : i ≤ j) :
      a.startAt i + (s+1) * (∑ n ∈ Ico i j, a.heft n) = a.startAt j := by
    induction j,h using Nat.le_induction with
    | base => simp
    | succ j h ih => rw [sum_Ico_succ_top h,mul_add,← add_assoc,ih,a.advance]
  have := ht _ _ (a.before h)
  have := a.position hu
  have := a.position (hu.trans h)
  unfold work; omega

lemma progress (ht : a.total ≤ t) : a.B*a.spent t ≤ a.d*t := by
  have hp := (a.paced (a.burst t)).trans (Nat.mul_le_mul_left _ (a.left ht))
  have hs := Nat.mul_le_mul_left a.B (a.budget ht)
  linarith

lemma shift1 (h : a.burst u+1 ≤ a.burst v) :
    a.heft (a.burst u) ≤ a.work u v := by
  unfold work
  rw [sum_eq_sum_Ico_succ_bot (by omega : a.burst u < a.burst v)]
  omega

lemma shift2 (h : a.burst u+2 ≤ a.burst v) :
    2*a.heft (a.burst u) ≤ a.work u v := by
  unfold work
  rw [sum_eq_sum_Ico_succ_bot (by omega : a.burst u < a.burst v),
    sum_eq_sum_Ico_succ_bot h]
  have : a.heft (a.burst u) ≤ a.heft (a.burst u+1) := a.growing (Nat.le_succ _)
  omega

end Cycle

end Erdos749.Duet
