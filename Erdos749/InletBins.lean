import Erdos749.SoundArc

/-! Digit bins of an affine hash. Distinct old integers with the
same low residue have distinct quotient digits, so their collision
probability is zero, rather than a loss of a whole layer. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}

variable [Fact P.Prime] [NeZero K] {a : ZMod P × ZMod P}

def bin (K : ℕ) (r : ZMod P) := K*r.val/P
def hash (K : ℕ) (a : ZMod P × ZMod P) (y : ℕ) : ZMod K :=
  ↑(y/P) - ↑(bin K (move a y))

def tray (Y : Finset ℕ) (a : ZMod P × ZMod P) (z : ZMod K) :=
  Y.filter fun y => hash K a y = z

theorem pos (P : ℕ) [Fact P.Prime] : 0 < P := (Fact.out : P.Prime).pos

lemma bin_lt (K : ℕ) [NeZero K] (r : ZMod P) : bin K r < K :=
  (Nat.div_lt_iff_lt_mul (pos P)).mpr (Nat.mul_lt_mul_of_pos_left r.val_lt (NeZero.pos _))

lemma bin_close {r s : ZMod P} (he : bin K r = bin K s) :
    s.val-r.val ≤ P/K := by
  have hh : bin K r * P ≤ K*r.val := Nat.div_mul_le_self ..
  have hu : K*s.val < (bin K r+1)*P :=
    (Nat.div_lt_iff_lt_mul (pos P)).mp (by rw [he]; exact Nat.lt_succ_self _)
  rw [Nat.add_mul,one_mul] at hu
  rw [Nat.le_div_iff_mul_le (NeZero.pos K),Nat.sub_mul,mul_comm s.val,mul_comm r.val]
  omega

lemma bin_card (z : ZMod K) :
    #({r : ZMod P | (bin K r : ZMod K)=z} : Finset _) ≤ P/K+1 := by
  let T := (univ : Finset (ZMod P)).filter fun r => (bin K r : ZMod K)=z
  rcases T.eq_empty_or_nonempty with h|h
  · change #T ≤ _; simp [h]
  obtain ⟨r,hr,hm⟩ := exists_min_image T ZMod.val h
  have hf (s : ZMod P) (hs : s ∈ T) : s.val-r.val ≤ P/K := by
    refine bin_close (K:=K) ?_
    have ht := (mem_filter.mp hr).2.trans (mem_filter.mp hs).2.symm
    exact ((ZMod.natCast_eq_natCast_iff ..).mp ht).eq_of_lt_of_lt (bin_lt ..) (bin_lt ..)
  rw [← card_range (P/K+1)]
  refine card_le_card_of_injOn (s:=T) (fun s => s.val-r.val) ?_ ?_
  · intro s hs
    exact mem_range.mpr (Nat.lt_succ_of_le (hf s hs))
  · intro s hs q hq he
    have := hm s hs
    have := hm q hq
    dsimp at he
    apply ZMod.val_injective
    omega

def collision (P K x y : ℕ) [Fact P.Prime] : Finset (ZMod P × ZMod P) :=
  univ.filter fun a => hash K a x = hash K a y

omit [NeZero K] in
lemma same_low (hx : x < P*K) (hy : y < P*K) (he : (x : ZMod P)=y)
    (hz : hash K a x=hash K a y) : x=y := by
  unfold hash at hz
  rw [he] at hz
  have hm := (ZMod.natCast_eq_natCast_iff ..).mp (sub_left_injective hz)
  have hh := hm.eq_of_lt_of_lt ((Nat.div_lt_iff_lt_mul (pos P)).mpr
    (by simpa only [mul_comm] using hx)) ((Nat.div_lt_iff_lt_mul (pos P)).mpr
      (by simpa only [mul_comm] using hy))
  have hg : x%P=y%P := (ZMod.natCast_eq_natCast_iff ..).mp he
  rw [← Nat.mod_add_div x P,← Nat.mod_add_div y P,hh,hg]


lemma collision_bound (hx : x < P*K) (hy : y < P*K) (hne : x ≠ y) :
    #(collision P K x y) ≤ P*(P/K+1) := by
  by_cases he : (x : ZMod P) = y
  · have hh : collision P K x y = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun a ha => hne ?_
      exact same_low hx hy he (mem_filter.mp ha).2
    simp [hh]
  have h := slices (T:=collision P K x y) (U:=univ) (k:=1) (c:=P/K+1)
    (fun a => move a y) (fun _ _ => mem_univ _)
  simp only [mul_one,card_univ,ZMod.card] at h
  apply h
  intro V hv hh
  rcases V.eq_empty_or_nonempty with h|⟨a,ha⟩
  · simp [h]
  let z : ZMod K := ↑(x/P) - hash K a y
  refine le_trans ?_ (bin_card (P:=P) z)
  refine card_le_card_of_injOn (fun s => move s x) ?_ ?_
  · intro s hs
    have hc := (mem_filter.mp (hv hs)).2
    change hash K s x = hash K s y at hc
    have hz : hash K s y = hash K a y := by unfold hash; rw [hh s hs a ha]
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (bin K (move s x) : ZMod K) = _
    rw [show z = ↑(x/P) - hash K a y from rfl,← hz,← hc,hash,sub_sub_cancel]
  · intro s hs t ht he'
    exact (double he).injective (Prod.ext he' (hh s hs t ht))

end Erdos749.Inlet
