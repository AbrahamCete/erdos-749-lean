import Erdos749.GlidePrice

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Glide

lemma T_gt : 1 < T := by linarith [T_big]

def phase (t : ℕ) : ℕ :=
  (exists_nat_pow_near (le_max_left 1 (t : ℝ)) T_gt).choose

def start (t : ℕ) : ℝ := if t = 0 then 0 else T ^ phase t

def lead (t : ℕ) : Bool := decide (phase t % 2 = 0)

def depth (i : Bool) (t : ℕ) : ℝ :=
  if i = lead t then P (start t) t else Q (start t) t

def mass (i : Bool) (t : ℕ) : ℝ :=
  if i = lead t then X (start t) t else Y (start t) t

lemma phase_spec {t : ℕ} (ht : 0 < t) :
    T ^ phase t ≤ (t:ℝ) ∧ (t:ℝ) < T ^ (phase t + 1) := by
  have a : (1:ℝ) ≤ t := by exact_mod_cast ht
  have h := (exists_nat_pow_near (le_max_left 1 (t : ℝ)) T_gt).choose_spec
  change T ^ phase t ≤ _ ∧ _ < T ^ (phase t + 1) at h
  rwa [max_eq_right a] at h

lemma bounds (t : ℕ) : 0 ≤ start t ∧ start t ≤ t ∧ (t:ℝ) ≤ T * start t := by
  by_cases ht : t = 0
  · simp [ht, start]
  obtain ⟨hl,hh⟩ := phase_spec (Nat.pos_of_ne_zero ht)
  rw [pow_succ'] at hh
  rw [start, ite_eq_right ht]
  exact ⟨pow_nonneg (by linarith [T_gt]) _, hl, hh.le⟩

lemma neighbours {l k : ℕ} (hl : 0 < l) (hlk : l ≤ k) (hb : k ≤ 2*l) :
    (start k = start l ∧ lead k = lead l) ∨
    (start k = T * start l ∧ lead k = !lead l) := by
  have a : phase l ≤ phase k := by
    by_contra! h
    have d := pow_le_pow_right₀ T_gt.le (show phase k + 1 ≤ phase l from h)
    exact (phase_spec (hl.trans_le hlk)).2.not_ge
      (d.trans ((phase_spec hl).1.trans (by exact_mod_cast hlk)))
  have b : phase k ≤ phase l + 1 := by
    by_contra! h
    have d := pow_le_pow_right₀ T_gt.le (show phase l + 1 + 1 ≤ phase k from h)
    have f := (phase_spec (hl.trans_le hlk)).1
    have g : (k:ℝ) ≤ 2*l := by exact_mod_cast hb
    rw [pow_succ'] at d
    linarith [mul_nonneg (show 0 ≤ T-2 by linarith [T_big])
      (pow_nonneg (show 0 ≤ T by linarith [T_gt]) (phase l+1)), (phase_spec hl).2]
  simp only [start, ite_eq_right hl.ne', ite_eq_right (hl.trans_le hlk).ne', lead]
  rcases Nat.eq_or_lt_of_le a with h|h
  · left
    rw [h]
    exact ⟨rfl, rfl⟩
  · right
    rw [show phase k = phase l + 1 by omega, pow_succ']
    refine ⟨rfl, ?_⟩
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    omega

lemma depth_sum (k : ℕ) : depth true k + depth false k = k := by
  cases h : lead k <;> simp [depth, Q, h]

lemma mass_sum (k : ℕ) : mass true k + mass false k = c * k := by
  cases h : lead k <;> simp [mass, Y, h]

lemma lower (i : Bool) (t : ℕ) : (t:ℝ) / 16 ≤ mass i t := by
  obtain ⟨a,b,d⟩ := bounds t
  unfold mass
  split
  · exact x_lower a b
  · exact y_lower a b d

lemma room (i : Bool) (t : ℕ) : 2 * mass i t ≤ depth i t := by
  obtain ⟨a,b,d⟩ := bounds t
  unfold mass depth
  split
  · exact x_room a b d
  · linarith [y_calm (start t) t t]

lemma depth_nonneg (i : Bool) (t : ℕ) : 0 ≤ depth i t := by
  linarith [lower i t, room i t, Nat.cast_nonneg (α := ℝ) t]

lemma depth_le (i : Bool) (t : ℕ) : depth i t ≤ t := by
  cases i <;> linarith [depth_sum t, depth_nonneg true t, depth_nonneg false t]

lemma step (i : Bool) (t : ℕ) : depth i t ≤ depth i (t+1) := by
  by_cases ht : t = 0
  · simpa [ht] using (depth_le i t).trans (show (t:ℝ) ≤ depth i (t+1) by
      rw [ht, Nat.cast_zero]; apply depth_nonneg)
  have f : (t:ℝ) ≤ ((t+1:ℕ):ℝ) := by exact_mod_cast Nat.le_succ t
  rcases neighbours (Nat.pos_of_ne_zero ht) (Nat.le_succ t) (by omega) with
    ⟨h,g⟩|⟨h,g⟩
  · unfold depth
    rw [h, g]
    split
    · exact p_mono _ f
    · exact q_mono _ f
  · have a := (bounds t).2.2
    have b := (bounds (t+1)).2.1
    rw [h] at b
    have x := (p_mono _ a).trans ((p_end _ (bounds t).1).le.trans (q_mono _ b))
    have y := (q_mono _ a).trans ((q_end _ (bounds t).1).le.trans (p_mono _ b))
    unfold depth
    rw [h, g]
    cases i <;> cases lead t <;> simp only [Bool.not_true, Bool.not_false, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false] <;> assumption

/-- The two prices coexist across every pair of epochs, irrespective of how
often the width of one prime lane has previously been cut back. -/
theorem single (i : Bool) {l k : ℕ} (hlk : l ≤ k) :
    Price l k (mass i l) (mass i k) (depth i l) := by
  by_cases h : 2*l ≤ k
  · exact price_of_far (by exact_mod_cast h) (room i l)
      (by linarith [lower i l, Nat.cast_nonneg (α := ℝ) l]) ((room i k).trans (depth_le i k))
  obtain ⟨a,b,d⟩ := bounds l
  obtain ⟨_,f,g⟩ := bounds k
  rcases neighbours (by omega : 0 < l) hlk (by omega) with ⟨s,t⟩|⟨s,t⟩
  · rw [s] at g
    unfold mass depth
    rw [s, t]
    split
    · exact x_price a b g
    · exact fun ha => (ha.not_ge (y_calm _ _ _)).elim
  · rw [s] at f g
    unfold mass depth
    rw [s, t]
    by_cases hi : i = lead l
    · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_right (by simp [hi])]
      exact fun ha => (x_switch a b d f g ha).2
    · have h' : i = !lead l := by revert hi; cases i <;> cases lead l <;> simp
      rw [ite_eq_right hi, ite_eq_right hi, ite_eq_left h']
      exact y_price a f

theorem joint {l k : ℕ} (hlk : l ≤ k)
    (ha : ∀ i, depth i l < mass i l + mass i k) :
    3*c*l ≤ 2*(1-c)*k := by
  by_cases h : 2*l ≤ k
  · have f : 2*(l:ℝ) ≤ k := by exact_mod_cast h
    unfold c
    linarith [Nat.cast_nonneg (α := ℝ) l]
  obtain ⟨a,b,d⟩ := bounds l
  obtain ⟨_,f,g⟩ := bounds k
  rcases neighbours (by omega : 0 < l) hlk (by omega) with ⟨s,t⟩|⟨s,t⟩
  · have z := ha (!lead l)
    simp [depth, mass, s, t] at z
    exact (z.not_ge (y_calm _ _ _)).elim
  · rw [s] at f g
    apply (x_switch a b d f g _).1
    simpa [depth, mass, s, t] using ha (lead l)

end Erdos749.Glide
