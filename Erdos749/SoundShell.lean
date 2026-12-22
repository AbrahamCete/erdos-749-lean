import Erdos749.SoundPages

/-! Positive lifts localize the larger summand. A receipt records
actual representatives, not just residues in two different periods. -/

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
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}

namespace Key


structure Slot (V : Key e R) (u w : ℕ) : Prop where
  start : amp e ≤ u
  high : u ≤ V.h
  short : w < amp e
  suffix : u < V.h → w=0

def shell (V : Key e R) (A : Finset (ZMod R)) (σ : ℕ → ZMod R)
    (S : WordSet (Tags e)) (u w : ℕ) :=
  tower (V.size u w) (V.page A σ S u w) (fun _ => Icc 8 64)

def cash (V : Key e R) (u a b k : ℕ) := a + V.ℓ *
  (turn (span V.h u) (V.zed a) b + k * span V.h u)

structure Slip (V : Key e R) (A : Finset (ZMod R)) (σ : ℕ → ZMod R)
    (S : WordSet (Tags e)) (u w x a b z k : ℕ) : Prop where
  low : a ∈ V.low A σ
  letter : b ∈ ink S V.h u (V.indexOf a)
  hem : z ∈ Sound.hem S w
  lift : k ∈ Icc 8 64
  eq : x = V.cash u a b (z+k*2^w)

lemma receipt (hx : x ∈ V.shell A σ S u w) : ∃ a b z k, V.Slip A σ S u w x a b z k := by
  obtain ⟨q,hq,k,hk,rfl⟩ := from_tower hx
  obtain ⟨r,hr,z,hz,rfl⟩ := from_tower hq
  obtain ⟨a,ha,y,hy,rfl⟩ := from_tower hr
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
  exact ⟨a,b,z,k,ha,hb,hz,hk,by rw [cash,size]; ring⟩

lemma slip_range (hx : x ∈ V.shell A σ S u w) :
    8*V.size u w ≤ x ∧ x < 65*V.size u w := by
  obtain ⟨q,hq,k,hk,rfl⟩ := from_tower hx
  obtain ⟨hl,hu⟩ := mem_Icc.mp hk
  have hh := mem_range.mp (V.inside _ _ _ _ _ hq)
  rw [mul_comm 8,mul_comm 65]
  exact ⟨(Nat.mul_le_mul_left _ hl).trans (Nat.le_add_left ..),below_product hh
    (show k < 65 by omega)⟩

lemma Slip.under (r : V.Slip A σ S u w x a b z k) : a < V.ℓ :=
  mem_range.mp (V.low_inside _ _ r.low)

lemma Slip.col (r : V.Slip A σ S u w x a b z k) : V.indexOf a ∈ names e :=
  index_ok r.low

lemma Slip.meter (r : V.Slip A σ S u w x a b z k) : b < span V.h u :=
  (mem_slice.mp r.letter).1

lemma Slip.cash_mod (r : V.Slip A σ S u w x a b z k) : x ≡ a [MOD V.ℓ] := by
  rw [r.eq,cash]; exact Nat.add_mul_mod_self_left ..

lemma Slip.low_mod (r : V.Slip A σ S u w x a b z k) : x%V.B.n = V.word a :=
  r.cash_mod.of_mul_right _

lemma Slip.word (r : V.Slip A σ S u w x a b z k) : x%V.B.n ∈ V.B.A :=
  r.low_mod.symm ▸ word_ok r.low

lemma Slip.aux (r : V.Slip A σ S u w x a b z k) :
    (x:ZMod R) - σ (x%V.B.n) ∈ A := by
  rw [r.low_mod,(ZMod.natCast_eq_natCast_iff ..).mpr (r.cash_mod.of_mul_left _)]
  exact (low_spec r.low).2

lemma Slip.partial (r : V.Slip A σ S u w x a b z k) (hw : w=0) :
    z + k*2^w = k := by
  have hh := hem_small r.hem
  rw [hw,pow_zero] at hh ⊢
  omega

lemma Slip.adjust (r : V.Slip A σ S u w x a b z k) (h : V.Slot u w) :
    z+k*2^w ≤ 64 ∨ span V.h u = V.s := by
  rcases h.high.eq_or_lt with hh | hh
  · right; rw [hh,span_full]; rfl
  · left; rw [r.partial (h.suffix hh)]; exact (mem_Icc.mp r.lift).2

end Key

end Erdos749.Sound
