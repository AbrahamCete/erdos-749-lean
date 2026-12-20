import Erdos749.DuetCycle

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Duet

namespace Cycle
variable {s : ℕ} (a : Cycle s) {t u v i j : ℕ}

def light (t : ℕ) : Fin a.m :=
  if t < a.total then a.toDial.lamp t else a.slot (a.burst t)

def level : ℕ → Fin a.m → ℕ
  | 0, _ => 0
  | t+1, i => level t i + if a.light t = i then 1 else 0

lemma levels (t : ℕ) : ∑ i, a.level t i = t := by
  induction t with
  | zero => simp [level]
  | succ t ih => simp [level,sum_add_distrib,ih]

lemma mono (h : u ≤ v) (i : Fin a.m) : a.level u i ≤ a.level v i := by
  apply monotone_nat_of_le_succ (f := fun t => a.level t i) _ h
  intro t
  exact (le_refl _).trans (show a.level t i ≤ a.level (t+1) i by rw [level]; omega)

lemma at_row {i : Fin a.m} (hj : j < a.level t i) :
    ∃ r < t, a.light r = i ∧ a.level r i = j := by
  induction t with
  | zero => simp [level] at hj
  | succ t ih =>
    by_cases h : j < a.level t i
    · obtain ⟨r,hr,h1,h2⟩ := ih h
      exact ⟨r,by omega,h1,h2⟩
    rw [level] at hj
    split_ifs at hj with hx
    · exact ⟨t,by omega,hx,by omega⟩
    · omega

lemma seed (ht : t ≤ a.total) (i : Fin a.m) :
    a.level t i = a.toDial.load t i := by
  induction t with
  | zero =>
    have := a.toDial.sum_eq {i} 0
    simp [Pulse.Dial.weight] at this
    exact this.1.symm
  | succ t ih =>
    rw [level,a.toDial.tick,ih (by omega),light,ite_eq_left (show t < a.total from ht)]

lemma loaded (i : Fin a.m) : a.level a.total i = a.w i := by
  have ht := a.pos_total
  have hs : a.toDial.idx a.total ≤ 1 :=
    Nat.find_min' (a.toDial.exists_gt a.total) (show a.total < a.total * Pulse.epoch (1+1)
      by change a.total < a.total * 2; omega)
  have he : a.toDial.idx a.total = 1 := by
    have hh := a.toDial.right a.total
    by_contra! h
    rw [Pulse.Dial.z,show a.toDial.idx a.total = 0 by omega] at hh
    simp [Pulse.epoch,Pulse.span] at hh
  have hz : a.toDial.z a.total = 1 := by rw [Pulse.Dial.z,he]; rfl
  rw [a.seed le_rfl i]
  simp [Pulse.Dial.load,Pulse.Dial.part,Pulse.Dial.offset,hz]

lemma steady (h : u ≤ v) {i : Fin a.m} (ht : ∀ t, u ≤ t → t < v → a.light t ≠ i) :
    a.level u i = a.level v i := by
  induction v, h using Nat.le_induction with
  | base => rfl
  | succ v h ih =>
    rw [level,ite_eq_right (ht v h (by omega)),add_zero]
    exact ih fun t hu hv => ht t hu (by omega)

lemma spent_eq (h : a.startAt j ≤ t) (h' : t ≤ a.startAt (j+1)) :
    a.level t (a.slot j) + a.startAt j = a.level (a.startAt j) (a.slot j) + t := by
  induction t,h using Nat.le_induction with
  | base => rfl
  | succ t h ih =>
    have ht := (a.begins.symm.le.trans (a.rise.monotone (Nat.zero_le j))).trans h
    have hf : a.light t = a.slot j := by
      rw [light,ite_eq_right ht.not_gt,a.pinned h h']
    rw [level,ite_eq_left hf]
    have := ih (by omega)
    omega

lemma idle (hi : i ≤ j) (hj : j < i+a.m) :
    a.level (a.startAt i) (a.slot j) = a.level (a.startAt j) (a.slot j) := by
  apply a.steady (a.rise.monotone hi)
  intro t ht hx
  have ht' := (a.begins.symm.le.trans (a.rise.monotone (Nat.zero_le i))).trans ht
  have hu : i ≤ a.burst t := by
    by_contra! hh
    exact (a.right t).not_ge ((a.rise.monotone hh).trans ht)
  have hv : a.burst t < j := a.rise.lt_iff_lt.mp ((a.left ht').trans_lt hx)
  rw [light,ite_eq_right ht'.not_gt]
  intro he
  have he' : j % a.m = a.burst t % a.m := congrArg Fin.val he.symm
  have hr := Nat.sub_mod_eq_zero_of_mod_eq he'
  rw [Nat.mod_eq_of_lt (by omega : j-a.burst t < a.m)] at hr
  omega

lemma head (j : ℕ) : a.level (a.startAt j) (a.slot j) = a.heft j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hp := a.pos
    by_cases hj : j < a.m
    · rw [← a.idle (Nat.zero_le _) (by omega : j < 0+a.m),a.begins,a.loaded]
      simp [slot,heft,Nat.div_eq_of_lt hj]
    let n := j - a.m
    have hn : n+a.m = j := by unfold n; omega
    have hf : a.slot n = a.slot j := by
      apply Fin.ext
      change n % a.m = j % a.m
      conv_rhs => rw [← hn,Nat.add_mod_right]
    have hm : a.heft j = (s+2)*a.heft n := by
      rw [← hn,heft,Nat.add_mod_right,Nat.add_div_right _ hp,pow_succ]
      unfold heft; ring
    have he := a.spent_eq (t := a.startAt (n+1)) (a.rise.monotone (Nat.le_succ n)) le_rfl
    rw [ih n (by omega),hf] at he
    rw [← a.idle (show n+1 ≤ j by omega) (by omega),hm]
    have := a.advance n
    linarith

end Cycle

end Erdos749.Duet
