import Erdos749.SoundAttach

/-! Running an arbitrary fresh-place reset until the first crossing of
three halves of the starting degree. No asymptotic distribution of the
primes in short intervals is used. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
open Power
variable {W : High} {T : Finset ℕ}


def live (B : Base e) := 2 * B.height < 3 * scale e

theorem Active.more (z : Active B T) (hb : live B) :
    ∃ (C : Base e) (W : High) (T' : Finset ℕ), Step B C W ∧ Active C T' := by
  obtain ⟨h,hp,ho,hm,hn⟩ :=
    fresh_prime z.start (z.degree.ge.trans (z.hi.trans (scale_next _)))
  have he := z.start
  have hh : e ≤ h :=
    Nat.lt_two_pow_self.le.trans ((Nat.pow_le_pow_right (by decide)
      (show e ≤ 505*e by omega)).trans hm)
  have hl : h*2 ≤ scale e := Power.mul hn (le_refl (2^1)) (by omega)
  have hs : 64 ≤ h := by omega
  obtain ⟨hg,hg'⟩ := point_ok hs
  have ht := z.lo
  have hu : B.height + h ≤ 2*scale e := by unfold live at hb; omega
  obtain ⟨C,W,g,hf,hw,hc,hδ,ha⟩ := attach z hg (reserved hs (by omega))
    (by rwa [hg']) (by rwa [hg']) (by rw [z.form]; exact chart_separate z.solid hs ho)
    (by rw [z.size,hg']; exact length_separate z.prime hs hp ho) (by rwa [hg'])
  rw [hg'] at hw
  have hh' : C.height = B.height + h := g.height.trans (congrArg _ hw)
  have ht' : spent (insert h T) = spent T + Scale.error W.h := by
    rw [spent,sum_insert ho,hw,add_comm]; rfl
  refine ⟨C,W,insert h T,g,he,ht.trans ?_,hh'.le.trans hu,?_,?_,?_,?_,hc,?_,?_⟩
  · rw [hh']; omega
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact hh
    exact z.large i hi
  · intro i hi
    rcases mem_insert.mp hi with rfl|hi
    · exact Or.inl hp
    exact z.prime i hi
  · rw [hf,z.form,chart,chart,prod_insert ho,mul_comm]
  · rw [g.next,z.size,High.s,hw,Power.length,Power.length,prod_insert ho,mul_comm]
  · rwa [ht']
  · rwa [ht']

structure Arc (e : ℕ) where
  N : ℕ
  B : ℕ → Base e
  W : ℕ → High
  start : 2048 ≤ e
  first : (B 0).height = scale e
  last : ¬ live (B N)
  step : ∀ i < N, Step (B i) (B (i+1)) (W i)
  active : ∀ i ≤ N, ∃ T, Active (B i) T

lemma time_bound {f : ℕ → ℕ} {a b d : ℕ} (h : ∀ i < b, f i + d ≤ f (i+1))
    (hu : a ≤ b) : f a + (b-a)*d ≤ f b := by
  induction b,hu using Nat.le_induction with
  | base => simp
  | succ b hb ih =>
    rw [Nat.succ_sub hb,Nat.succ_mul,← add_assoc]
    exact (Nat.add_le_add_right (ih fun i hi => h i (by omega)) d).trans (h b (by omega))

theorem walking (he : 2048 ≤ e) : Nonempty (Arc e) := by
  obtain ⟨B,hB,z⟩ := starting he
  let State := {C : Base e // ∃ T, Active C T}
  have hn : live B := by rw [live,hB]; have hs := Nat.two_pow_pos (1002*e); unfold scale; omega
  obtain ⟨_,W,_,_⟩ := z.more hn
  have hh (C : State) : ∃ (D : State) (U : High), live C.val → Step C.val D.val U := by
    by_cases hc : live C.val
    · obtain ⟨T,ht⟩ := C.property
      obtain ⟨D,U,T',g,hd⟩ := ht.more hc
      exact ⟨⟨D,T',hd⟩,U,fun _ => g⟩
    exact ⟨C,W,fun h => False.elim (hc h)⟩
  choose next place hp using hh
  let F : ℕ → State := Nat.rec ⟨B,_,z⟩ (fun _ x => next x)
  have hw (i : ℕ) (hi : live (F i).val) :
      Step (F i).val (F (i+1)).val (place (F i)) := hp (F i) hi
  have hx : ∃ i, ¬live (F i).val := by
    by_contra! h
    let m := 2 * scale e
    have hu := time_bound (f:=fun i => (F i).val.height) (b:=m) (a:=0) (d:=1)
      (fun i _ => by rw [(hw i (h i)).height]; have := (place (F i)).pos; omega) (by omega)
    simp only [Nat.sub_zero,mul_one] at hu
    have ht := h m
    unfold live at ht
    dsimp [m] at hu ht
    omega
  exact ⟨Nat.find hx,fun i => (F i).val,fun i => place (F i),he,hB,Nat.find_spec hx,
    fun i hi => hw i (not_not.mp (Nat.find_min hx hi)),fun i _ => (F i).property⟩

end Erdos749.Sound
