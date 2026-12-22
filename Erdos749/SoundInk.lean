import Erdos749.SoundMajor

/-! A free catalogue of single-level sets, in addition to the contact
graphs. Count the points selected on each set rather than rounding a
probability on each layer. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}
variable {e : ℕ}

abbrev Strip (I : Type) := ℕ × WordSet I

def Exact (L : Finset I) (h : ℕ) (X : Strip I) :=
  X.2 ⊆ stockade L h ∧ ∀ x ∈ X.2, x.1 = X.1

def Mark (S : WordSet I) (e : ℕ) (X : Strip I) :=
  #(S ∩ X.2) * 2^(X.1/2) ≤ broad e * 2^(X.1/2) + 3*amp e*#X.2

def Sparse (S : WordSet I) (L : Finset I) (e h : ℕ) :=
  ∀ v ≤ h, ∀ i ∈ L, ∀ m ≤ 2^v, #(slice S v m i) ≤ 8192*amp e*2^(v/2)

def span (h v : ℕ) := if v=h then 2^v - 1 else 2^v

lemma span_le (h v : ℕ) : span h v ≤ 2^v := by unfold span; split; exact Nat.sub_le ..; exact le_rfl
lemma span_ge (hh : 0 < h) (v : ℕ) : 2^v ≤ 2*span h v := by
  unfold span
  split
  · next he =>
    have : 2 ≤ 2^v := Nat.pow_le_pow_right (n:=2) (i:=1) (by decide) (by omega)
    omega
  · omega

lemma span_pos (hh : 0 < h) (v : ℕ) : 0 < span h v := by
  have := span_ge hh v
  have := Nat.two_pow_pos v
  omega

lemma span_partial (hv : v < h) : span h v = 2^v := ite_eq_right hv.ne
@[simp] lemma span_full (h : ℕ) : span h h = 2^h-1 := ite_eq_left rfl

def Complete (S : WordSet I) (L : Finset I) (e h : ℕ) :=
  ∀ v ≤ h, ∀ i ∈ L, ∀ j ∈ L, Covered S v (span h v) i j (amp e)

def ink (S : WordSet I) (h v : ℕ) (i : I) := slice S v (span h v) i

variable {X : Strip I} {S : WordSet I}

lemma marked (hX : Exact L h X) (e : ℕ) :
    Safe (toss L (amp e) h) (fun S => Mark S e X) (exp (-(broad e:ℝ))) := by
  have hp : ∀ x ∈ X.2, (toss L (amp e) h).p x ≤ pitch (amp e) X.1 := by
    intro x hx
    rw [← hX.2 _ hx]
    exact prob_le ..
  apply (Safe.single (D:=toss L (amp e) h) hX.1 hp (broad e)).weaken
  intro S _ hs
  rw [pitch,← mul_div_assoc,← mul_div_assoc] at hs
  have hi := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (2:ℝ)^(X.1/2))
  rw [add_mul,div_mul_cancel₀ _ (by positivity),← mul_assoc 3,mul_right_comm 3] at hi
  unfold Mark
  exact_mod_cast hi

namespace Canvas
variable (c : Canvas L e h)
include c

theorem marks {U : Finset (Strip I)} (hu : #U ≤ 2^(quota e))
    (hf : ∀ X ∈ U, Exact L h X) :
    Safe (toss L (amp e) h) (fun S => ∀ X ∈ U, Mark S e X) (exp (-8)) := by
  have hi := quota_money c.start c.high
  have hh := plenty e
  have he : quota e+8 ≤ broad e := by omega
  simpa only [Nat.cast_ofNat] using
    Safe.group (R:=fun X S => Mark S e X) hu he (fun X hX => marked (hf X hX) e)

theorem sparse : Safe (toss L (amp e) h) (fun S => Sparse S L e h) (exp (-8)) := by
  have hs := c.combine (P:=fun v i _ S =>
    #(slice S v (2^v) i) ≤ margin e + 6*amp e*2^(v/2))
    (fun _ hv _ hi _ _ => size_slice hv le_rfl hi (amp e) (margin e))
  apply hs.weaken
  intro S _ hs v hv i hi m hm
  have he : slice S v m i ⊆ slice S v (2^v) i := by
    intro b hb
    obtain ⟨hl,hr⟩ := mem_slice.mp hb
    exact mem_slice.mpr ⟨hl.trans_le hm,hr⟩
  refine ((card_le_card he).trans (hs _ hv _ hi _ hi)).trans ?_
  have hc := Nat.mul_le_mul_left (amp e) (Nat.one_le_two_pow (n:=v/2))
  unfold margin
  rw [mul_assoc,mul_assoc]
  omega

theorem complete (f : ℕ → ℕ) (hl : ∀ v, f v ≤ 2^v) (hu : ∀ v, 2^v ≤ 2*f v) :
    Safe (toss L (amp e) h)
      (fun S => ∀ v ≤ h, ∀ i ∈ L, ∀ j ∈ L, Covered S v (f v) i j (amp e)) (exp (-8)) :=
  c.combine (P:=fun v i j S => Covered S v (f v) i j (amp e))
    fun v hv _ hi _ hj => coverage hv (hl v) (hu v) hi hj (ready c.start)

end Canvas

structure Chosen (S : WordSet I) (L : Finset I) (e h : ℕ)
    (C : Finset (Chart I)) (U : Finset (Strip I)) : Prop where
  small : Sparse S L e h
  cover : Complete S L e h
  tail : Separate L h (tailPrice e) (tailArm e) S
  solo : Separate L h (soloPrice e) (arm e) S
  whole : Joint L h e C S
  fits : ∀ X ∈ U, Mark S e X

/-- All conclusions concern the *same* finite suite of labelled digits.
The large stationary degree is not a parameter in any probability bound. -/
theorem Canvas.choose [Fintype I] (c : Canvas L e h)
    (hi : Fintype.card I ≤ 2^(122*e)) {C : Finset (Chart I)} {U : Finset (Strip I)}
    (hc : #C ≤ 2^(quota e)) (hu : #U ≤ 2^(quota e))
    (hf : ∀ X ∈ U, Exact L h X) :
    ∃ S ⊆ stockade L h, ∀ m, 0 < m → m ≤ h → Chosen S L e m C U := by
  have ha := c.complete (fun v => 2^v) (fun _ => le_rfl) (fun _ => by omega)
  have hb := c.complete (fun v => span (max v 1) v)
    (fun _ => span_le ..) (fun v => span_ge (by omega) _)
  have hs := c.sparse.both (ha.both (hb.both (c.suffixes.both
    (c.singles.both ((c.large hi hc).both (c.marks hu hf))))))
  have he : exp (-8) < 1 / 8 := by
    rw [exp_neg,← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith [add_one_le_exp (8:ℝ)])
  obtain ⟨S,hS,h₁,h₂,h₂',h₃,h₄,h₅,h₆⟩ := hs.witness (by linarith)
  refine ⟨S,hS,fun m hm hm' => ⟨fun v hv => h₁ _ (hv.trans hm'),?_,
    fun v hv => h₃ _ (hv.trans hm'),fun v hv => h₄ _ (hv.trans hm'),
    fun v hv => h₅ _ (hv.trans hm'),h₆⟩⟩
  intro v hv i hi j hj
  rcases hv.eq_or_lt with rfl|hv
  · simpa only [max_eq_left (show 1 ≤ v by omega)] using h₂' _ hm' i hi j hj
  · rw [span_partial hv]
    exact h₂ v (hv.le.trans hm') i hi j hj

end Erdos749.Sound
