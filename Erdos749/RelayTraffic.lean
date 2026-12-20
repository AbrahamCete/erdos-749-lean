import Erdos749.RelayWheel

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

namespace Wheel
variable (a : Wheel) {u v t : ℕ}

def weight (s : Finset (Fin a.m)) (t : ℕ) := ∑ i ∈ s, a.load t i
def mobile (u v : ℕ) := univ.filter (fun i => a.load u i < a.load v i)

lemma mem {i} : i ∈ a.mobile u v ↔ a.load u i < a.load v i := by simp [mobile]

lemma frozen (h : u ≤ v) {i} (hi : i ∉ a.mobile u v) : a.load u i = a.load v i :=
  le_antisymm (a.mono h _) (le_of_not_gt (mt a.mem.mpr hi))

lemma weight_mono (s : Finset (Fin a.m)) (h : u ≤ v) :
    a.weight s u ≤ a.weight s v := sum_le_sum fun i _ => a.mono h i

lemma sum_eq (s : Finset (Fin a.m)) (t : ℕ) :
    a.weight s t + a.weight sᶜ t = t := by
  rw [weight,weight,sum_add_sum_compl,a.total]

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
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans (a.at_most_one _)
  exact (Nat.mul_le_mul_right _ hc).trans (one_mul _).le

lemma bound (h : u ≤ v) (i : Fin a.m) (hi : i ∈ a.mobile u v) :
    4 * a.load u i ≤ a.load v i +
      (if a.Partial u i then 12 * a.z v + 3 else 0) +
      (if a.Partial v i then 3 * a.z v else 0) := by
  replace hi := a.mem.mp hi
  by_cases hu : a.Partial u i
  · simp only [hu, ↓reduceIte]
    have := a.high v i
    omega
  by_cases hv : a.Partial v i
  · simp only [hv, ↓reduceIte]
    have h' : a.load u i ≤ a.z v := by
      rcases (a.earlier h).eq_or_lt with he|hl
      · unfold Partial at hu hv
        have := a.same he; omega
      · exact (a.high u i).trans (a.jump hl)
    omega
  · have := a.changed h hi hu hv; omega

/-- Only the old alphabet sizes of clocks which actually moved have
to be paid for. The endpoint charge is O(v/m), not O(v). -/
lemma traffic (h : u ≤ v) :
    3 * a.weight (a.mobile u v) u + u ≤ v + 15 * a.z v + 3 := by
  have ht := sum_le_sum (s := a.mobile u v) (a.bound h)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← weight, ← weight] at ht
  have := a.fee (a.mobile u v) u (12*a.z v+3)
  have := a.fee (a.mobile u v) v (3*a.z v)
  have := a.transfer h
  omega

lemma small (t : ℕ) : a.z t ≤ t / a.m :=
  (Nat.le_div_iff_mul_le a.pos).mpr (by rw [mul_comm]; exact a.left t)

lemma growth (n : ℕ) {t : ℕ} (ht : a.m * (4*n+1) ≤ t) (i : Fin a.m) :
    n < a.load t i := by
  have hz : n < a.z t := by
    by_contra! h
    exact (a.right t).not_ge ((Nat.mul_le_mul_left _ (by omega)).trans ht)
  exact hz.trans_le (a.low t i)

/-- The lamp that advanced on row t. -/
lemma advances (t : ℕ) : ∃ i, a.load t i < a.load (t+1) i := by
  by_contra! he
  have h := sum_le_sum (s := univ) (fun i _ => he i)
  rw [total,total] at h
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
  rw [sum_add_distrib,total,total] at hc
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

end Wheel

end Erdos749.Relay
