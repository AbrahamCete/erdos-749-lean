import Erdos749.CedarZipper
import Erdos749.CanopyGrowth

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {p q : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

/-! Refine Canopy's delayed prefix tree, without changing its geometric
boundaries. A base-H clock with Q digits of separation controls how
many zippers can be open at once. -/

structure Plan (c : Config) where
  h : ℕ
  L : ℕ
  B : ℕ
  Q : ℕ
  qp : 0 < Q
  pow : c.H = 2^h
  code : Code L h B

def root (s : ℕ) := Rod.binary (Nat.log 2 s)

lemma root_pow (s : ℕ) : root (2^s) = Rod.binary s := by
  simp [root,Nat.log_pow]

lemma root_size (hs : Dyad s) : (root s).size = s := by
  obtain ⟨e,rfl⟩ := hs
  rw [root_pow,Rod.binary_size]

lemma root_mul (hs : Dyad s) (ht : Dyad t) : root (s*t) = (root s).join (root t) := by
  obtain ⟨i,rfl⟩ := hs
  obtain ⟨j,rfl⟩ := ht
  rw [← pow_add,root_pow,root_pow,root_pow,Rod.binary_add]

lemma root_chain (hs : Dyad s) (ht : Dyad t) (h : s ≤ t) :
    ∃ p : Rod, root t = p.join (root s) := by
  obtain ⟨i,rfl⟩ := hs
  obtain ⟨j,rfl⟩ := ht
  have he := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  exact ⟨Rod.binary (j-i),by rw [root_pow, root_pow,← Rod.binary_add,Nat.sub_add_cancel he]⟩

lemma fuse_unique (hf : Fuse c s l) (hg : Fuse c t l) : s = t := by
  rcases lt_trichotomy s t with h|h|h
  · exact False.elim (hg.wide.not_ge (hf.width.trans (hf.power.jump hg.power h)))
  · exact h
  · exact False.elim (hf.wide.not_ge (hg.width.trans (hg.power.jump hf.power h)))

lemma fuse_size (hf : Fuse c s l) : l.b/s*s = l.b := Nat.div_mul_cancel hf.step

lemma fuse_count (hf : Fuse c s l) : 1 < l.b/s ∧ l.b/s ≤ c.H := by
  have hp := hf.power.pos
  have h1 := hf.wide
  have he := fuse_size hf
  have h2 := hf.width
  rw [← he] at h1 h2
  exact ⟨lt_of_not_ge (fun hh => h1.not_ge ((Nat.mul_le_mul_right s hh).trans_eq (one_mul _))),
    Nat.le_of_mul_le_mul_right h2 hp⟩

namespace Plan

variable (P : Plan c)

def speed := c.H^(P.Q+13)
def steps := (2^P.h)^12
def live := Code.space P.L P.h P.B

lemma sp : 0 < P.speed := pow_pos c.hp _
lemma bp : 0 < P.B := P.code.one

lemma even : 2 ∣ P.speed := by
  have he : 0 < P.h := by
    have := c.big
    rw [P.pow] at this
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at this
    omega
  rw [speed,P.pow]
  exact dvd_pow (dvd_pow_self _ he.ne') (by omega)

lemma pace : 2*P.steps * c.H^P.Q ≤ P.speed := by
  rw [speed,pow_add,mul_comm,steps,← P.pow]
  exact Nat.mul_le_mul_left _ (by rw [pow_succ c.H 12,mul_comm 2]; exact Nat.mul_le_mul_left _ c.big)

lemma fast : 2*P.steps ≤ P.speed :=
  (Nat.le_mul_of_pos_right _ (pow_pos c.hp _)).trans P.pace

/-- A transition occurs at an odd multiple of the ground unit. -/
def phase (S : Shell c) (s : ℕ) (l : Leaf) := ((2*S.n-tick s l)*P.speed+s)/(2*s)

lemma phase_short (hs : 0 < s) (he : P.phase S s l < P.steps) :
    (2*S.n-tick s l)*c.H^P.Q < s := by
  have hh := (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*s)).mp he
  have hp : 0 < c.H^P.Q := pow_pos c.hp _
  apply Nat.lt_of_mul_lt_mul_left (a := P.speed)
  calc
    _ = ((2*S.n-tick s l)*P.speed)*c.H^P.Q := by ring
    _ < P.steps*(2*s)*c.H^P.Q := Nat.mul_lt_mul_of_pos_right (by omega) hp
    _ = (2*P.steps*c.H^P.Q)*s := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ P.pace

lemma phase_done (hs : 0 < s) (he : 2*l.stop+18*s ≤ 2*S.n) :
    P.steps ≤ P.phase S s l := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*s)).mpr
  rw [show P.steps*(2*s) = s*(2*P.steps) by ring]
  exact (Nat.mul_le_mul (by unfold tick; omega) P.fast).trans (Nat.le_add_right ..)

lemma phase_one (hs : 0 < s) (hle : T.n ≤ S.n)
    (hgap : (2*S.n-2*T.n)*P.speed ≤ s) :
    P.phase T s l ≤ P.phase S s l ∧ P.phase S s l ≤ P.phase T s l + 1 := by
  unfold phase
  have he : 2*S.n-tick s l ≤ 2*T.n-tick s l+(2*S.n-2*T.n) := by omega
  have hw := Nat.mul_le_mul_right P.speed he
  rw [add_mul] at hw
  refine ⟨Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _),?_⟩
  rw [← Nat.add_div_right _ (by omega : 0 < 2*s)]
  exact Nat.div_le_div_right (by omega)

end Plan

end Erdos749.Cedar
