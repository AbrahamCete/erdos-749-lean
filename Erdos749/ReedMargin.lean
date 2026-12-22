import Erdos749.ReedPower

/-! A logarithmic number of selector bits suffices. The small error
from sampling outside the unit group is displayed separately. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Power

variable {B : Bed} {j d D : ℕ}

set_option maxRecDepth 8192 in
lemma headroom (hj : 1024 ≤ j) (hD : 2^(1002*j) ≤ D) : ripeAt j (D/2) := by
  have hx : 1 + (1 + (9 + j + 1000*(j+1)) + 1) ≤ 1002*j := by omega
  have hh := mul (show 488 ≤ 2^9 by decide) (Nat.lt_two_pow_self (n:=j)).le le_rfl
  have hf : 488*j*cutoff j ≤ 2^(9+j+1000*(j+1)) :=
    mul hh (show cutoff j ≤ 2^(1000*(j+1)) from le_rfl) le_rfl
  have hg := mul (show 2 ≤ 2^1 by decide) hf le_rfl
  have hi := add hg (relax (show 64 ≤ 2^6 by decide) (by omega)) le_rfl
  have he := (mul (show 2 ≤ 2^1 by decide) hi hx).trans hD
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by rw [mul_comm]; exact he)

lemma many_trials (hj : 1024 ≤ j) : 2^(61*j-1) ≤ #(tags (labels j)) := by
  rw [card_tags,labels]
  have h := Nat.one_le_two_pow (n:=61*j-1)
  have he : 2^(61*j-1)*2 = 2^(61*j) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

variable {R : Type*} [CommRing R] [Fintype R] {E : Word →+* R} {f : Word}

lemma trials_exact {m : ℕ} (D : Station E f) (hB : Clean B) (hE : Safe E B) (hj : 1024 ≤ j)
    (hu : 2^(1002*j) ≤ f.natDegree) (hv : f.natDegree ≤ 2^(m+1)) (hw : j + (m+m+4) ≤ 1884*j+(61*j-1+(61*j-1))) :
    2^j ≤ trialsMean (labels j) (stock E (barn B j (f.natDegree/2))) := by
  let G := stock E (barn B j (f.natDegree/2))
  have hd : f.natDegree/2 ≤ 2^m := by rw [pow_succ] at hv; omega
  have hh : Fintype.card R * 2^(1884*j) ≤ 2^(m+m+4) * #G :=
    discount D hB hE (headroom hj hu) rfl hd
  have ha := many_trials hj
  have hb : 2^(61*j-1+(61*j-1)) ≤ #(tags (labels j) ×ˢ tags (labels j)) := by
    rw [card_product,pow_add]
    exact Nat.mul_le_mul ha ha
  have he : 2^j * Fintype.card R ≤ #(tags (labels j) ×ˢ tags (labels j))*#G := by
    apply le_of_mul_le_mul_left _ (Nat.two_pow_pos (1884*j))
    calc
      _ = 2^j * (Fintype.card R * 2^(1884*j)) := by ring
      _ ≤ 2^j * (2^(m+m+4) * #G) := Nat.mul_le_mul_left _ hh
      _ ≤ 2^(1884*j) * (2^(61*j-1+(61*j-1))*#G) := by
        rw [← mul_assoc,← pow_add,← mul_assoc,← pow_add]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hw)
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hb)
  rw [trialsMean,proportion,← mul_div_assoc,le_div_iff₀ (by positivity)]
  exact_mod_cast he

lemma trials_floor (D : Station E f) (hB : Clean B) (hE : Safe E B) (hj : 1024 ≤ j)
    (hu : 2^(1002*j) ≤ f.natDegree) (hv : f.natDegree ≤ 2^(1002*j+1)) :
    2^j ≤ trialsMean (labels j) (stock E (barn B j (f.natDegree/2))) :=
  trials_exact D hB hE hj hu hv (by omega)

set_option maxRecDepth 8192 in
lemma trials_full (D : Station E f) (hB : Clean B) (hE : Safe E B) (hj : 2048 ≤ j)
    (hu : 2^(1002*j) ≤ f.natDegree) (hv : f.natDegree ≤ 2^(1002*(j+1))) :
    2^j ≤ trialsMean (labels j) (stock E (barn B j (f.natDegree/2))) :=
  trials_exact (m:=1002*(j+1)) D hB hE (by omega) hu
    (hv.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))) (by omega)

def deficit (R : Type*) [CommRing R] [Fintype R] : ℝ := 1 - proportion (invertible R)

lemma deficit_pos (R : Type*) [CommRing R] [Fintype R] : 0 ≤ deficit R :=
  sub_nonneg.mpr (prop_le _)

lemma miss {G : Finset R} (h : 2^j ≤ trialsMean (labels j) G) :
    missRate (labels j) G ≤ Scale.error j + 2 * deficit R :=
  add_le_add_left (one_div_le_one_div_of_le (by positivity) h) _

lemma tiny (j : ℕ) : Scale.error (precision j) ≤ Scale.error j := by
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by unfold precision width labels; omega))

end Power

end Erdos749.Reed
