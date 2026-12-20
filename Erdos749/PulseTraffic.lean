import Erdos749.PulseDial

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Pulse

namespace Dial
variable (a : Dial) {u v t : ℕ}

def weight (s : Finset (Fin a.m)) (t : ℕ) := ∑ i ∈ s, a.load t i
def mobile (u v : ℕ) := univ.filter (fun i => a.load u i < a.load v i)

lemma mem {i} : i ∈ a.mobile u v ↔ a.load u i < a.load v i := by simp [mobile]

lemma frozen (h : u ≤ v) {i} (hi : i ∉ a.mobile u v) : a.load u i = a.load v i :=
  le_antisymm (a.mono h _) (le_of_not_gt (mt a.mem.mpr hi))

lemma weight_mono (s : Finset (Fin a.m)) (h : u ≤ v) :
    a.weight s u ≤ a.weight s v := sum_le_sum fun i _ => a.mono h i

lemma sum_eq (s : Finset (Fin a.m)) (t : ℕ) :
    a.weight s t + a.weight sᶜ t = t := by
  rw [weight,weight,sum_add_sum_compl,a.sum_load]

lemma transfer (h : u ≤ v) :
    a.weight (a.mobile u v) v + u = a.weight (a.mobile u v) u + v := by
  have he : a.weight (a.mobile u v)ᶜ u = a.weight (a.mobile u v)ᶜ v :=
    sum_congr rfl fun _ hi => a.frozen h (mem_compl.mp hi)
  have := a.sum_eq (a.mobile u v) u
  have := a.sum_eq (a.mobile u v) v
  omega

lemma fee (s : Finset (Fin a.m)) (t b : ℕ) :
    ∑ i ∈ s, (if a.Partial t i then b else 0) ≤ b := by
  rw [← sum_filter, sum_const, smul_eq_mul]
  have hc : (s.filter (a.Partial t)).card ≤ 1 :=
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans (a.unique _)
  exact (Nat.mul_le_mul_right _ hc).trans (one_mul _).le

def Paced (B d : ℕ) := ∀ i < a.m, B * a.w i ≤ d * (a.total + a.init i)

variable {B d : ℕ}

lemma zone (ht : a.total ≤ t) : span (a.z t) = a.z t := by
  have hh := a.right t
  by_cases hz : a.z t = 0
  · rw [hz] at hh
    simp [span] at hh
    omega
  · unfold span; omega

lemma paced (ha : a.Paced B d) (ht : a.total ≤ t) {i} (hi : a.Partial t i) :
    B * (a.w i * a.z t) ≤ d * t := by
  have hh := (a.position hi).1
  unfold endAt offset at hh
  rw [a.zone ht] at hh
  rw [← mul_assoc]
  apply le_trans (Nat.mul_le_mul_right _ (ha _ i.isLt))
  rw [mul_assoc,add_mul]
  exact Nat.mul_le_mul_left _ (by omega)

lemma filled (h : u ≤ v) (hu : a.total ≤ u) (i : Fin a.m) (hh : a.load u i < a.load v i)
    (hx : ¬a.Partial u i) (hy : ¬a.Partial v i) : 2*a.load u i ≤ a.load v i := by
  have ha := a.low u i
  have hb := a.high u i
  have hc := a.low v i
  have hd := a.high v i
  unfold Partial at hx hy
  rw [a.zone hu,mul_add] at hb hx
  rw [a.zone (hu.trans h),mul_add] at hd hy
  rcases (a.earlier h).eq_or_lt with he|hl
  · rw [a.same he] at ha hb hx
    omega
  · have hi := a.jump hl
    rw [a.zone hu] at hi
    have hz := Nat.mul_le_mul_left (a.w i) hi
    rw [mul_add] at hz
    by_cases h1 : a.idx u + 1 = a.idx v
    · have h2 : a.z v = a.z u + a.z u := by unfold z; rw [← h1,next]; exact congrArg _ (a.zone hu)
      rw [h2,mul_add] at hc hd hy
      omega
    · have ht : a.z u + a.z u + (a.z u + a.z u) ≤ a.z v := by
        have h2 : epoch (a.idx u + 1 + 1) ≤ a.z v := rises.monotone (by omega)
        rw [next,next] at h2
        change a.z u + span (a.z u) + span (a.z u + span (a.z u)) ≤ a.z v at h2
        rw [a.zone hu] at h2
        unfold span at h2
        omega
      have := Nat.mul_le_mul_left (a.w i) ht
      simp only [mul_add] at this
      omega

lemma bound (ha : a.Paced B d) (h : u ≤ v) (hu : a.total ≤ u)
    (i : Fin a.m) (hi : i ∈ a.mobile u v) :
    2 * (B * a.load u i) ≤ B * a.load v i +
      (if a.Partial u i then 2 * (d*v) else 0) +
      (if a.Partial v i then d*v else 0) := by
  replace hi := a.mem.mp hi
  have hc := Nat.mul_le_mul_left B hi.le
  by_cases hx : a.Partial u i
  · have hh := Nat.mul_le_mul_left B (a.high u i)
    rw [a.zone hu,mul_add,mul_add] at hh
    have hz := (a.paced ha hu hx).trans (Nat.mul_le_mul_left d h)
    rw [ite_eq_left hx]
    omega
  by_cases hy : a.Partial v i
  · have hu' : a.load u i ≤ a.w i*a.z v := by
      rcases (a.earlier h).eq_or_lt with he|hl
      · have hb := a.low u i
        have hd := a.high u i
        unfold Partial at hx hy
        rw [a.same he] at hb hd hx
        omega
      · exact (a.high u i).trans (Nat.mul_le_mul_left _ (a.jump hl))
    have hz := (Nat.mul_le_mul_left B hu').trans (a.paced ha (hu.trans h) hy)
    rw [ite_eq_right hx,ite_eq_left hy]
    omega
  rw [ite_eq_right hx,ite_eq_right hy,add_zero,add_zero,mul_left_comm]
  exact Nat.mul_le_mul_left _ (a.filled h hu _ hi hx hy)

/-- Full bursts pay for their own old alphabet using the high test.
The exceptional charges are twice one burst at the left endpoint
and one burst at the right. -/
lemma traffic (ha : a.Paced B d) (h : u ≤ v) (hu : a.total ≤ u) :
    B * a.weight (a.mobile u v) u ≤ B*(v-u) + 3*(d*v) := by
  have ht := sum_le_sum (s := a.mobile u v) (a.bound ha h hu)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← weight, ← weight] at ht
  have := a.fee (a.mobile u v) u (2*(d*v))
  have := a.fee (a.mobile u v) v (d*v)
  have he := congrArg (B * ·) (a.transfer h)
  simp only [mul_add] at he
  rw [Nat.mul_sub]
  omega

/-- The lamp that advanced on row t. -/
lemma advances (t : ℕ) : ∃ i, a.load t i < a.load (t+1) i := by
  by_contra! he
  have h := sum_le_sum (s := univ) (fun i _ => he i)
  rw [sum_load,sum_load] at h
  omega

def lamp (t : ℕ) := (a.advances t).choose

lemma light (t : ℕ) : a.load t (a.lamp t) < a.load (t+1) (a.lamp t) :=
  (a.advances t).choose_spec

lemma tick (t : ℕ) (i : Fin a.m) :
    a.load (t+1) i = a.load t i + if a.lamp t = i then 1 else 0 := by
  have h : ∀ j, a.load t j + (if a.lamp t = j then 1 else 0) ≤ a.load (t+1) j := by
    intro j
    split_ifs with hj
    · subst j; exact a.light t
    · simpa using a.mono (Nat.le_succ t) j
  apply le_antisymm _ (h i)
  by_contra! hi
  have hc := sum_lt_sum (s := univ) (fun j _ => h j) ⟨i,mem_univ _,hi⟩
  rw [sum_add_distrib,sum_load,sum_load] at hc
  simp at hc

lemma at_row {i : Fin a.m} {j : ℕ} (hj : j < a.load t i) :
    ∃ r < t, a.lamp r = i ∧ a.load r i = j := by
  induction t with
  | zero =>
    have := (a.sum_eq {i} 0)
    simp [weight] at this
    omega
  | succ t ih =>
    by_cases h : j < a.load t i
    · obtain ⟨r,hr,h1,h2⟩ := ih h
      exact ⟨r,by omega,h1,h2⟩
    rw [a.tick] at hj
    split_ifs at hj with hx
    · exact ⟨t,by omega,hx,by omega⟩
    · omega

end Dial

end Erdos749.Pulse
