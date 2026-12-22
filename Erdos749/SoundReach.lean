import Erdos749.SoundBase

/-! A coordinate persists through arbitrarily many resets. Only a
one-step high spacing condition is required. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}


structure High where
  K : Type
  [fieldK : Field K]
  [finK : Fintype K]
  h : ℕ
  H : Place K h
  d : Dial K (period h)
  card : Fintype.card K = 2^h
  pos : 0 < h

attribute [instance] High.fieldK High.finK

abbrev High.s (W : High) := period W.h

structure Beneath {R : Type} [CommRing R] [Fintype R] {n : ℕ}
    (E : Word →+* R) (c : Dial R n) (C : Base e) : Prop where
  dvd : n ∣ C.n
  scan : ∀ {p : ℕ} {P Q : Word}, C.E P = C.c.read p * C.E Q → E P = c.read p * E Q
  unit : ∀ {P : Word}, IsUnit (C.E P) → IsUnit (E P)

abbrev Below (B C : Base e) := Beneath B.E B.c C
abbrev Through (W : High) (C : Base e) := Beneath W.H.read W.d C

lemma below_self (B : Base e) : Below B B := ⟨dvd_refl _,id,id⟩

lemma Beneath.trans {R : Type} [CommRing R] [Fintype R] {n : ℕ}
    {E : Word →+* R} {c : Dial R n} (g : Beneath E c B) (h : Below B C) :
    Beneath E c C :=
  ⟨g.dvd.trans h.dvd,fun h' => g.scan (h.scan h'),fun h' => g.unit (h.unit h')⟩

def High.ξ (W : High) (C : Base e) (j : Tags e) :=
  (W.H.read (tag C.θ j))⁻¹

variable {W : High}

structure Step (B C : Base e) (W : High) : Prop where
  low : Below B C
  high : Through W C
  next : C.n = B.n * W.s
  height : C.height = B.height + W.h
  min : 2^(505*e) ≤ W.h
  max : W.h ≤ 2^(507*e)
  cop : B.n.Coprime W.s
  apart : W.H.read B.f ≠ 0
  fresh : ∀ P ∈ B.stock, W.H.read P ≠ 0
  gap : Spaced W.H (B.depth+C.depth-B.height) (Power.width e+3) (names e) (W.ξ C)

lemma Step.width (g : Step B C W) :
    B.depth+C.depth-B.height+(B.depth+C.depth-B.height) ≤ W.h := by
  rw [Base.depth,Base.depth,g.height]
  omega

lemma Beneath.read {R : Type} [CommRing R] [Fintype R] {n : ℕ}
    {E : Word →+* R} {c : Dial R n} (g : Beneath E c C) (hp : p ∈ C.A) :
    E (C.pat p) = c.read p * E (tag C.θ (C.col p)) := g.scan (C.read hp)

lemma Beneath.alive {R : Type} [CommRing R] [Fintype R] {n : ℕ}
    {E : Word →+* R} {c : Dial R n} (g : Beneath E c C) (hp : p ∈ C.A) :
    IsUnit (E (tag C.θ (C.col p))) := g.unit (by rw [C.encoded]; exact C.unit hp)

def remainder (B C : Base e) (t : ℕ) :=
  residue B.f (B.target t) B.θ C.θ

lemma Beneath.product (g : Below B C) (hp : p ∈ B.A) (hq : q ∈ C.A)
    (ht : p+q ≡ t [MOD B.n]) :
    B.pat p * C.pat q %ₘ B.f = remainder B C t (B.col p) (C.col q) := by
  apply B.st.low
  change B.E (B.pat p * C.pat q) =
    B.E (B.target t * tag B.θ (B.col p) * tag C.θ (C.col q))
  rw [map_mul,B.read hp,g.read hq,map_mul,map_mul,B.locate,← (B.c.same ..).mpr ht,B.c.add]
  ring

lemma Base.tight (B : Base e) : B.depth+B.depth ≤ B.height := by rw [depth]; omega

lemma Base.anchor_eq (hp : p ∈ B.A) (hq : q ∈ B.A) (ht : p+q ≡ t [MOD B.n]) :
    B.pat p * B.pat q = anchor B.f (B.depth+B.depth) (remainder B B t (B.col p) (B.col q)) :=
  recognize B.st.monic ((B.packet.shape _ (B.kept hp)).mul (B.packet.shape _ (B.kept hq)))
    ((below_self B).product hp hq ht) B.tight

end Erdos749.Sound
