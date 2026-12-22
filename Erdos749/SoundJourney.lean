import Erdos749.SoundWalk

/-! No loss of a factor per high place in the conversion from degree
to integer period. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}


lemma Active.lower {T : Finset ℕ} (z : Active B T) : 2^B.height ≤ 2*B.n := by
  have he := z.start
  have hs : (4:ℝ) ≤ 2^e :=
    (show (4:ℝ) = 2^2 by norm_num).le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hu := z.loss.trans (Power.spent_small z.large ((scale_lower e).trans
    (z.lo.trans z.degree.le)))
  have ht : Power.deficit B.R ≤ 1/2 := by
    refine hu.trans ?_
    rw [Scale.error]
    field_simp
    linarith
  rw [Power.deficit,proportion,B.c.card,B.st.volume] at ht
  have hv : (1:ℝ)/2 ≤ B.n / (2^B.height : ℕ) := by
    change 1 - (B.n : ℝ) / (2^B.height : ℕ) ≤ 1/2 at ht
    linarith
  rw [le_div_iff₀ (by positivity)] at hv
  have hw : ((2^B.height : ℕ) : ℝ) ≤ 2 * B.n := by linarith
  exact_mod_cast hw

lemma Base.upper (B : Base e) : B.n ≤ 2^B.height := by
  rw [← B.c.card]
  exact (card_le_univ _).trans B.st.volume.le

lemma High.positive (W : High) : 0 < W.s := period_pos W.pos

namespace Arc
variable (G : Arc e)

lemma below (hij : i ≤ j) (hj : j ≤ G.N) : Below (G.B i) (G.B j) := by
  induction j,hij using Nat.le_induction with
  | base => exact below_self _
  | succ j _ ih => exact (ih (by omega)).trans (G.step j hj).low

lemma through (hij : i < j) (hj : j ≤ G.N) : Through (G.W i) (G.B j) :=
  (G.step i (hij.trans_le hj)).high.trans (G.below hij hj)

lemma climb (hij : i ≤ j) (hj : j ≤ G.N) :
    (G.B i).height + (j-i)*2^(505*e) ≤ (G.B j).height :=
  time_bound (f:=fun i => (G.B i).height) (fun k hk =>
    ((Nat.add_le_add_left (G.step k (hk.trans_le hj)).min _).trans
      (G.step k (hk.trans_le hj)).height.ge)) hij

lemma mono (hij : i ≤ j) (hj : j ≤ G.N) :
    (G.B i).height ≤ (G.B j).height := le_trans (Nat.le_add_right ..) (G.climb hij hj)

lemma span (hi : i ≤ G.N) : (G.B i).height ≤ 2*scale e :=
  (G.active i hi).choose_spec.hi

lemma lower (hi : i ≤ G.N) : 2^(G.B i).height ≤ 2*(G.B i).n :=
  (G.active i hi).choose_spec.lower

lemma steps : G.N ≤ 2^(497*e+1) := by
  have hu := G.climb (Nat.zero_le _) le_rfl
  rw [G.first,Nat.sub_zero] at hu
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (505*e))
  rw [← pow_add,show 497*e+1+505*e=1002*e+1 by omega,pow_succ]
  have hv := G.span (le_refl G.N)
  unfold scale at hu hv
  omega

lemma length : 0 < G.N := by
  have hn := G.last
  by_contra! h
  rw [show G.N = 0 by omega,live,G.first] at hn
  have hp := Nat.two_pow_pos (1002*e)
  unfold scale at *
  omega

def ratio (i j : ℕ) := (G.B j).n / (G.B i).n
def rise (i j : ℕ) := (G.B j).height - (G.B i).height

lemma multiply (hij : i ≤ j) (hj : j ≤ G.N) :
    (G.B i).n * G.ratio i j = (G.B j).n :=
  Nat.mul_div_cancel' (G.below hij hj).dvd

lemma ratio_pos (hij : i ≤ j) (hj : j ≤ G.N) : 0 < G.ratio i j := by
  have h := (G.B j).pos
  rw [← G.multiply hij hj] at h
  exact Nat.pos_of_mul_pos_left h

lemma size (hij : i ≤ j) (hj : j ≤ G.N) :
    2^G.rise i j ≤ 2*G.ratio i j := by
  apply Nat.le_of_mul_le_mul_right _ (G.B i).pos
  calc
    _ ≤ 2^G.rise i j * 2^(G.B i).height := Nat.mul_le_mul_left _ (G.B i).upper
    _ = 2^(G.B j).height := by rw [← pow_add,rise,Nat.sub_add_cancel (G.mono hij hj)]
    _ ≤ 2*(G.B j).n := G.lower hj
    _ = _ := by rw [← G.multiply hij hj,mul_assoc,mul_comm (G.ratio ..)]

lemma upper (hi : i ≤ G.N) : (G.B i).n ≤ 2^(2*scale e) :=
  (G.B i).upper.trans (Nat.pow_le_pow_right (by decide) (G.span hi))

end Arc

end Erdos749.Sound
