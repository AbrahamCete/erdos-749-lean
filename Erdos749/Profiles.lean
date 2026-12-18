import Erdos749.Coordinates

open Finset Real Filter Module Erdos749.Packets Erdos749.Projection AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Affine

variable {p a b k u r D R H N : ℕ} {S T : Finset ℕ} {θ ε ρ : ℝ}

/-!
The valuation profile ignores sign. For the zero slope use the zero
profile; that slope will be counted separately.
-/

def vp (n : ℕ) : Profile := fun p => n.factorization p
def profile (q : ℚ) : Profile := vp q.num.natAbs - vp q.den

def small (H : ℕ) (q : ℚ) :=
  ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a ≤ H ∧ b ≤ H ∧ |q| = (a:ℚ)/b

variable {x y : ℚ} {c d : ℕ}

lemma ratio_iff (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    (a:ℚ)/b = (c:ℚ)/d ↔ vp a - vp b = vp c - vp d := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  have he : (a:ℚ)*d = (c:ℚ)*b ↔ a*d = c*b := by norm_cast
  rw [he,sub_eq_sub_iff_add_eq_add]
  have hm (x y : ℕ) (hx : 0 < x) (hy : 0 < y) : vp (x*y) = vp x + vp y := by
    funext p
    simp [vp,Nat.factorization_mul hx.ne' hy.ne']
  rw [← hm a d ha hd,← hm c b hc hb]
  refine ⟨fun h => by rw [h],?_⟩
  intro h
  refine Nat.eq_of_factorization_eq (by positivity) (by positivity) ?_
  intro p
  have hp := congrFun h p
  simpa [vp] using hp

lemma abs_quotient (x : ℚ) : |x| = (x.num.natAbs:ℚ)/x.den := by
  have he := congrArg (fun t : ℚ => |t|) (Rat.num_div_den x)
  simpa [abs_div,Nat.cast_natAbs] using he.symm

lemma profile_of_fraction (ha : 0 < a) (hb : 0 < b) (h : |x| = (a:ℚ)/b) :
    profile x = vp a - vp b := by
  have hh : 0 < |x| := h.symm ▸ (by positivity : 0 < (a:ℚ)/b)
  have hn := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr (abs_pos.mp hh))
  exact (ratio_iff (Nat.pos_of_ne_zero hn) hb' ha hb).mp ((abs_quotient x).symm.trans h)
where
  hb' := Rat.den_pos x

lemma profile_mul (hx : x ≠ 0) (hy : y ≠ 0) : profile (x*y) = profile x + profile y := by
  have ha := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hx))
  have hb := x.den_pos
  have hc := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hy))
  have hd := y.den_pos
  rw [profile_of_fraction (Nat.mul_pos ha hc) (Nat.mul_pos hb hd)
    (show |x*y| = (↑(x.num.natAbs*y.num.natAbs):ℚ)/↑(x.den*y.den) by
      rw [abs_mul,abs_quotient x,abs_quotient y,div_mul_div_comm]; push_cast; rfl)]
  funext p
  simp only [profile,vp,Pi.sub_apply,Pi.add_apply, Nat.factorization_mul ha.ne' hc.ne',
    Nat.factorization_mul hb.ne' hd.ne',Finsupp.add_apply,Nat.cast_add]
  ring

@[simp] lemma profile_zero : profile 0 = 0 := by
  funext p
  simp [profile,vp]

@[simp] lemma profile_one : profile 1 = 0 := by
  simp [profile]

lemma profile_mul_mem {W : Space} (hx : profile x ∈ W) (hy : profile y ∈ W) :
    profile (x*y) ∈ W := by
  by_cases h : x=0
  · simp [h]
  by_cases h' : y=0
  · simp [h']
  rw [profile_mul h h']
  exact W.add_mem hx hy

end Erdos749.Affine
