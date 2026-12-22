import Erdos749.BasinReel

/-! The two slopes on the meter. Near the join the square root
saving in each local volume estimate leaves a small polynomial
margin; later only a very rough bound on a short interval is needed. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}
variable {R C J : ℕ}

open Erdos749.Reed

def storage (m k e : ℕ) := 2^(m+k+501*e+5)
def discount (k e : ℕ) := k-(501*e+6)
def mild (e : ℕ) := e/16
def duty (e s t : ℕ) := if 2^(s+64*amp e) ≤ t then amp e else mild e

lemma mild_le (he : 2048 ≤ e) : mild e ≤ amp e := by
  have := amp_big he
  unfold mild
  omega

lemma mild_pos (he : 2048 ≤ e) : 0 < mild e := by unfold mild; omega

lemma min_duty (h : Window e s) (t : ℕ) : mild e ≤ duty e s t := by
  unfold duty
  split
  · exact mild_le h.start
  · exact le_rfl

lemma concentrated (h₁ : ∀ y ∈ Y, y < 2^s)
    (h₂ : ∀ t, sumRep (↑Y) t ≤ scale e)
    (h : Opening e s P K m k) :
    #(rolled Y (P*K)) ≤ storage m k e := by
  refine card_image_le.trans ?_
  have hd := h.exact_scale
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  refine (absolute h₁ h₂).trans ?_
  unfold storage
  rw [← pow_mul]
  exact Power.mul (Power.mul (le_refl (2^1)) (le_refl (2^s)) le_rfl)
    (le_refl (2^(1002*e))) (by omega)

lemma setup (h : Window e s) (o : Opening e s P K m k) (hK : 2^scale e ≤ K) :
    501*e+6 ≤ k ∧ scale e ≤ m := by
  have h₁ := Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ)) |>.mp
    (hK.trans o.clock.few)
  have := h.comfort
  have := amp_big h.start
  have := o.clock.thin
  omega

lemma stores (h : Window e s) (o : Opening e s P K m k) (hK : 2^scale e ≤ K) :
    storage m k e ≤ P ∧ 2*K^2 ≤ storage m k e ∧
    2*storage m k e ≤ K*2^(m-discount k e) := by
  obtain ⟨hl,hm⟩ := setup h o hK
  have hh := o.clock.thin
  unfold storage discount
  refine ⟨le_trans ?_ o.clock.prime_low,?_,?_⟩
  · rw [show (4:ℕ)=2^2 by decide,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · rw [sq]
    exact Power.mul (le_refl (2^1)) (Power.mul o.clock.few o.clock.few le_rfl) (by omega)
  · refine le_trans ?_ (Nat.mul_le_mul_right _ o.clock.many)
    rw [← pow_add]
    exact Power.mul (le_refl (2^1)) le_rfl (by omega)

end Erdos749.Basin
