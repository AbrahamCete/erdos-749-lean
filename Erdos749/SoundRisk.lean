import Erdos749.ReedRate

/-! A union calculus for tests on a single nonuniform sample. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators

open Real Draw
variable {V I : Type*} {D : Draw V} {P Q : Finset V → Prop} {a b : ℝ}

def loss (P : Finset V → Prop) (S : Finset V) : ℝ := if P S then 0 else 1

def Safe (D : Draw V) (P : Finset V → Prop) (a : ℝ) : Prop :=
  D.avg (loss P) ≤ a

lemma Safe.witness (h : Safe D P a) (ha : a < 1) : ∃ S ⊆ D.pool, P S := by
  obtain ⟨S,hs,hh⟩ := D.draw (loss P)
  refine ⟨S,hs,?_⟩
  have he := lt_of_le_of_lt (hh.trans h) ha
  by_contra hn
  simp [loss,hn] at he

lemma Safe.mono (h : Safe D P a) (hab : a ≤ b) : Safe D P b :=
  le_trans h hab

lemma Safe.weaken (h : Safe D P a) (hp : ∀ S ⊆ D.pool, P S → Q S) : Safe D Q a := by
  apply le_trans _ h
  apply D.mono
  intro S hs
  unfold loss
  by_cases hp' : P S
  · simp [hp', hp S hs hp']
  · rw [ite_eq_right hp']
    split <;> norm_num

lemma Safe.both (h : Safe D P a) (h' : Safe D Q b) :
    Safe D (fun S => P S ∧ Q S) (a+b) := by
  apply le_trans _ (add_le_add h h')
  rw [← D.add]
  apply D.mono
  intro S _
  by_cases hp : P S <;> by_cases hq : Q S <;> norm_num [loss,hp,hq]

lemma Safe.by_cost {f : Finset V → ℝ} (hf : D.avg f ≤ a)
    (hn : ∀ S ⊆ D.pool, 0 ≤ f S) (h : ∀ S ⊆ D.pool, f S < 1 → P S) : Safe D P a := by
  apply le_trans _ hf
  apply D.mono
  intro S hs
  unfold loss
  split
  · exact hn _ hs
  · next hp => exact le_of_not_gt (fun he => hp (h _ hs he))

lemma Safe.every {F : Finset I} {R : I → Finset V → Prop}
    (h : ∀ i ∈ F, Safe D (R i) a) :
    Safe D (fun S => ∀ i ∈ F, R i S) (#F * a) := by
  apply le_trans _ (D.pay_avg (w:=fun i => loss (R i)) h)
  apply D.mono
  intro S _
  have hn : ∀ i ∈ F, 0 ≤ loss (R i) S := by
    intro i _
    unfold loss
    split <;> norm_num
  by_cases hr : ∀ i ∈ F, R i S
  · rw [loss,ite_eq_left hr]
    exact pay_nonneg _ _ _ hn
  · rw [loss,ite_eq_right hr]
    push Not at hr
    obtain ⟨i,hi,hr⟩ := hr
    have hh := pay_one (w:=fun i => loss (R i)) hn hi
    rwa [loss,ite_eq_right hr] at hh

lemma debit {n k : ℕ} (hn : n ≤ 2^k) : (n:ℝ) ≤ exp k := by
  refine le_trans (b:=(2:ℝ)^k) (by exact_mod_cast hn) ?_
  rw [← mul_one (k : ℝ),exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le _

lemma Safe.book {F : Finset I} {R : I → Finset V → Prop} {k : ℕ}
    (hf : #F ≤ 2^k) (he : (k : ℝ) + b ≤ a)
    (h : ∀ i ∈ F, Safe D (R i) (exp (-a))) :
    Safe D (fun S => ∀ i ∈ F, R i S) (exp (-b)) := by
  apply (Safe.every h).mono
  refine (mul_le_mul_of_nonneg_right (debit hf) (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  linarith

lemma Safe.volume [Fintype I] {R : I → Finset V → Prop} {k : ℕ}
    (hf : Fintype.card I ≤ 2^k) (he : (k : ℝ) + b ≤ a)
    (h : ∀ i, Safe D (R i) (exp (-a))) :
    Safe D (fun S => ∀ i, R i S) (exp (-b)) := by
  have h' := Safe.book (F:=univ) (R:=R) (by simpa using hf : #(@univ I _) ≤ 2^k)
    he (fun i _ => h i)
  exact h'.weaken fun S _ hs i => hs i (mem_univ _)

lemma Safe.fee {G : Finset I} {U : I → Finset V} {t : ℝ}
    (ht : 0 ≤ t) (hu : ∀ i ∈ G, U i ⊆ D.pool) (L : ℝ) :
    Safe D (fun S => ∀ J ∈ lists G U, (∀ i ∈ J, U i ⊆ S) →
      t * #J < L + (exp t - 1) * D.mass G U) (exp (-L)) :=
  Safe.by_cost (D.cheap G U ht L hu) (fun S _ => D.fee_pos G U ht L S)
    (fun _ _ h _ hj hn => D.funded G U ht h hj hn)

lemma Safe.pure {U : Finset V} (hu : U ⊆ D.pool)
    (hf : ∀ x ∈ U, D.p x = 1) : Safe D (fun S => U ⊆ S) 0 := by
  have he : D.avg (win U) = 1 := (D.win_prob hu).trans (prod_eq_one hf)
  have hh : D.avg (loss (fun S => U ⊆ S)) + D.avg (win U) = 1 := by
    rw [← D.add]
    refine (D.congr (g:=fun _ => 1) ?_).trans (D.const _)
    intro S _
    unfold win loss
    split <;> norm_num
  unfold Safe
  linarith

end Erdos749.Sound
