import Erdos749.BasinGlance

/-! The width of one sliding window is measured in initial periods.
The distance from the join is measured in actual stamp bits. -/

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

variable {M q a h : ℕ} {T U : Finset ℕ} {A : Finset (ZMod R)}
    {V : Key e R} {σ : ℕ → ZMod R} {S : WordSet (Tags e)} {D : Production e R c}


lemma shade [Fact R.Prime] (h : mature e c) (D : Production e R c) :
    #D.A ≤ 2^(50*scale e+e+1) := by
  apply (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
  rw [sq,← pow_mul]
  exact (small_square D.ballast.cap).trans (Power.mul D.ballast.upper h.small (by omega))

lemma width (D : Production e R c) :
    3*D.dawn < (D.G.B 0).n * R * 2^(amp e+8) := by
  have hh := D.G.lower (Nat.zero_le _)
  rw [D.G.first] at hh
  have h₁ := Nat.mul_le_mul_right (2^amp e) (Nat.mul_le_mul_left R hh)
  have hp := Nat.mul_pos (Nat.mul_pos (D.G.B 0).pos D.gate.pos) (Nat.two_pow_pos (amp e))
  unfold Production.dawn Production.point Production.date
  rw [D.G.first,pow_add,pow_add]
  rw [show 2^8 = (256:ℕ) by decide]
  rw [show R * (2 * (D.G.B 0).n) * 2^amp e =
    2*((D.G.B 0).n*R*2^amp e) by ring] at h₁
  rw [← mul_assoc R,← mul_assoc (_ * R)]
  omega

lemma scale_min (o : Opening e s P D.dawn m k) : 101*scale e ≤ 2*k+2 := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
  apply le_trans _ o.clock.few
  unfold Production.dawn Production.point Production.date
  rw [D.G.first,show 101*scale e = 100*scale e+scale e by omega,pow_add]
  exact (Nat.mul_le_mul D.ballast.lower.le
    (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..))).trans
      (Nat.le_mul_of_pos_left _ (by decide))

lemma late_location (o : Opening e s P K m k) (ht : 2^(s+64*amp e) ≤ t)
    (hx : x ∈ options P K t) : K * 2^(64*amp e) ≤ x := by
  have hp : 0 < P := lt_of_lt_of_le (by positivity) o.clock.prime_low
  have hh : 16*(K*2^(64*amp e)) ≤ t/P := by
    rw [Nat.le_div_iff_mul_le hp]
    refine le_trans ?_ ht
    rw [pow_add,show 16*(K*2^(64*amp e))*P=16*(P*K)*2^(64*amp e) by ring]
    exact Nat.mul_le_mul_right _ o.low
  have := (mem_Icc.mp hx).1
  have := Nat.le_mul_of_pos_right K (Nat.two_pow_pos (64*amp e))
  omega

lemma advances (o : Opening e s P D.dawn m k) (ht : 2^(s+64*amp e) ≤ t)
    (hi : i < D.N) (hv : v ∈ (D.row i).levels) (hx : x ∈ board (D.scene i v) P D.dawn t) :
    62*amp e ≤ D.G.rise 0 i + min v (D.row i).h := by
  obtain ⟨hl,hu⟩ := mem_inter.mp hx
  have ha := (late_location o ht hu).trans (D.scene_range hi hl).2.le
  unfold Production.dawn Production.point Production.date at ha
  rw [D.G.first] at ha
  have hc : scale e+amp e+64*amp e ≤ D.stamp i v+7 := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp
    apply Nat.le_of_mul_le_mul_left _ D.gate.pos
    rw [pow_add _ _ (64*amp e),pow_add _ _ 7,← mul_assoc,← mul_assoc]
    have := Nat.le_mul_of_pos_left (R*2^(scale e+amp e)) (by decide : 0 < (20:ℕ))
    apply le_trans (Nat.mul_le_mul_right _ this)
    exact ha.trans (by rw [mul_comm 65]; exact Nat.mul_le_mul_left _ (by decide))
  have hi' := D.G.mono (Nat.zero_le _) hi.le
  have hs := (Key.slot hv).short
  have := D.G.start
  have := Key.delay_floor D.G.start
  unfold Arc.rise Production.stamp at *
  rw [D.G.first] at *
  omega

end Erdos749.Basin
