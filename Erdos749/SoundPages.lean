import Erdos749.SoundRotations

/-! Quotient, stationary auxiliary, moving digit and short suffix in
that order. The same choice of shifts is used at every level. -/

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


def low (V : Key e R) (A : Finset (ZMod R)) (σ : ℕ → ZMod R) :=
  tower V.B.n V.B.A (fun p => axle V.B.n R p A σ)

lemma low_inside (V : Key e R) (A : Finset (ZMod R)) (σ : ℕ → ZMod R) :
    V.low A σ ⊆ range V.ℓ :=
  tower_inside (fun _ hp => mem_range.mpr (V.B.inside hp)) (fun _ _ => filter_subset ..)

lemma low_near (V : Key e R) (hA : Page.Covers A A) (σ : ℕ → ZMod R) :
    Near V.ℓ (V.low A σ) (V.low A σ) (lowError e) := by
  let : NeZero R := ⟨V.pos.ne'⟩
  have hh := tower_near (F:=fun p => axle V.B.n R p A σ) (G:=fun p => axle V.B.n R p A σ)
    V.B.pos V.pos le_rfl V.near (fun p _ q _ => axle_near V.regular hA p q σ)
  rwa [add_zero] at hh

def word (V : Key e R) (a : ℕ) := a%V.B.n
def indexOf (V : Key e R) (a : ℕ) := V.B.col (V.word a)
def ptr (V : Key e R) (a : ℕ) := V.B.pat (V.word a)

lemma low_spec (ha : a ∈ V.low A σ) :
    V.word a ∈ V.B.A ∧ (a:ZMod R) - σ (V.word a) ∈ A := by
  obtain ⟨p,hp,u,hu,rfl⟩ := from_tower ha
  rw [word,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (V.B.inside hp)]
  exact ⟨hp,(mem_filter.mp hu).2⟩

lemma word_ok (ha : a ∈ V.low A σ) : V.word a ∈ V.B.A := (low_spec ha).1

lemma index_ok (ha : a ∈ V.low A σ) : V.indexOf a ∈ names e := V.B.name (word_ok ha)

lemma ptr_ok (ha : a ∈ V.low A σ) : V.ptr a ∈ V.B.stock := V.B.kept (word_ok ha)

lemma read_ok (ha : a ∈ V.low A σ) : V.W.H.read (V.ptr a) ≠ 0 :=
  V.step.fresh _ (ptr_ok ha)

def zed (V : Key e R) (a : ℕ) := phase V.W.d V.clean a (V.W.H.read (V.ptr a))

lemma zed_lt (V : Key e R) (a : ℕ) : V.zed a < V.s := Glass.index_lt ..

def digit (V : Key e R) (S : WordSet (Tags e)) (u a : ℕ) :=
  rotate (ink S V.h u (V.indexOf a)) (span V.h u) (V.zed a)

def text (V : Key e R) (A : Finset (ZMod R)) (σ : ℕ → ZMod R)
    (S : WordSet (Tags e)) (u : ℕ) :=
  tower V.ℓ (V.low A σ) (V.digit S u)

def page (V : Key e R) (A : Finset (ZMod R)) (σ : ℕ → ZMod R)
    (S : WordSet (Tags e)) (u w : ℕ) :=
  tower (V.ℓ * span V.h u) (V.text A σ S u) (fun _ => hem S w)

def size (V : Key e R) (u w : ℕ) := V.ℓ * span V.h u * 2^w

lemma size_pos (V : Key e R) (u w : ℕ) : 0 < V.size u w :=
  Nat.mul_pos (Nat.mul_pos V.positive (span_pos V.W.pos _)) (Nat.two_pow_pos w)

lemma digit_near (g : V.Drawn S) (hu : u ≤ V.h)
    (ha : a ∈ V.low A σ) (hb : b ∈ V.low A σ) :
    Near (span V.h u) (V.digit S u a) (V.digit S u b) (Scale.error e) :=
  rotate_near (span_pos V.W.pos _)
    (g.cover _ hu _ (index_ok ha) _ (index_ok hb)) _ _

lemma inside (V : Key e R) (A : Finset (ZMod R)) (σ : ℕ → ZMod R)
    (S : WordSet (Tags e)) (u w : ℕ) : V.page A σ S u w ⊆ range (V.size u w) :=
  tower_inside (tower_inside (V.low_inside ..)
    (fun _ _ => rotate_inside (span_pos V.W.pos _) _))
      (fun _ _ => rotate_inside (Nat.two_pow_pos _) _)

theorem page_near (g : V.Drawn S) (hA : Page.Covers A A) (hu : u ≤ V.h)
    (hw : w < amp e) (σ : ℕ → ZMod R) :
    Near (V.size u w) (V.page A σ S u w) (V.page A σ S u w) (12*Scale.error e) := by
  rw [show 12*Scale.error e = lowError e + Scale.error e + Scale.error e by unfold lowError; ring]
  exact tower_near (Nat.mul_pos V.positive (span_pos V.W.pos _)) (Nat.two_pow_pos _)
    (Scale.error_pos _).le (tower_near V.positive (span_pos V.W.pos _)
      (Scale.error_pos _).le (V.low_near hA σ)
        (fun _ ha _ hb => digit_near g hu ha hb)) (fun _ _ _ _ => hem_near g hw)

end Key

end Erdos749.Sound
