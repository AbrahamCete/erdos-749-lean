import Erdos749.CedarSlopes

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e h i j k m n r s R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x y t z : Tape p} {g : ℕ → ZMod p}
  {f f' : Table p} {B : Finset (Address p)} {G : Finset (Shell c)} {P : Plan c}

/-! Long-window random translations, evaluated strictly after their
keys. Both sides of a comparison use the same finite table. -/

namespace Plan

variable (P : Plan c)

def pin (S : Shell c) (j : ℕ) (x : Tape p) : Row p :=
  (S.n,j,fun i => if P.start S j ≤ i ∧ i < S.key j then x i else 0)

def rise (S : Shell c) (J : Finset ℕ) (f : Table p) (x : Tape p) : Tape p :=
  fun i => ∑ j ∈ J, if i ∈ S.band j then f (P.pin S j x,i) else 0

def check (S : Shell c) (g : ℕ → ZMod p) (f : Table p) (x : Tape p) :=
  g S.n • P.raw S x + P.rise S S.active f x

def pulse (T S : Shell c) (g : ℕ → ZMod p) :=
  signal (P.raw T) (P.raw S) (g T.n) (g S.n)

def demand (T S : Shell c) (g : ℕ → ZMod p) (f : Table p) (t x : Tape p) :=
  P.check T g f x + P.check S g f (t-x)

lemma demand_sum (T S : Shell c) (g : ℕ → ZMod p) (f : Table p) (t x : Tape p) :
    P.demand T S g f t x =
      P.pulse T S g t x + P.rise T T.active f x + P.rise S S.active f (t-x) := by
  unfold demand check pulse signal
  abel

lemma pin_eq : P.pin S j x = P.pin S j y ↔
    ∀ i, P.start S j ≤ i → i < S.key j → x i = y i := by
  simp only [pin,Prod.mk.injEq,true_and,funext_iff]
  constructor
  · intro h i hi hh;simpa [hi,hh] using h i
  · intro h i;split
    next hi => exact h i hi.1 hi.2
    next => rfl

lemma pin_early (he : clip 0 a x = clip 0 a y) (hj : S.key j ≤ a) :
    P.pin S j x = P.pin S j y :=
  P.pin_eq.mpr (fun i _ hi => initial_eq.mp he i (hi.trans_le hj))

lemma pin_inj (hf : Far T S s) (hx : x ∈ words p T.n) (hy : y ∈ words p T.n)
    (he : clip 0 (P.pivot T s) x = clip 0 (P.pivot T s) y)
    (hk : P.pin S s (t-x) = P.pin S s (t-y)) : x = y := by
  apply word_ext hx hy
  intro i hi
  rcases lt_or_ge i (P.pivot T s) with ha|ha
  · exact initial_eq.mp he _ ha
  · exact sub_right_inj.mp (P.pin_eq.mp hk i ((P.window hf).trans ha) (hi.trans_le hf.first))

lemma pin_mem (S : Shell c) (j : ℕ) (x : Tape p) : (P.pin S j x).2.2 ∈ words p S.n := by
  rw [in_words]
  intro i hi
  simp [pin,show ¬ i < S.key j by have := S.key_le j;omega]

lemma rise_same {J : Finset ℕ}
    (he : ∀ j ∈ J, i ∈ S.band j → f (P.pin S j x,i) = f' (P.pin S j y,i)) :
    P.rise S J f x i = P.rise S J f' y i := by
  apply sum_congr rfl
  intro j hj
  split
  next hi => exact he j hj hi
  next => rfl

lemma check_mem (S : Shell c) (g : ℕ → ZMod p) (f : Table p) (x : Tape p) :
    P.check S g f x ∈ words p S.n := by
  rw [in_words]
  intro i hi
  rw [check,Pi.add_apply,Pi.smul_apply,in_words.mp (P.raw_mem S x) i hi,smul_zero,zero_add]
  exact sum_eq_zero fun j hj => ite_eq_right (fun h => hi.not_gt (Shell.band_end hj h))

def Loaded (B : Finset (Address p)) (S : Shell c) :=
  ∀ j ∈ S.active, ∀ (x : Tape p), ∀ i ∈ S.band j, (P.pin S j x,i) ∈ B

lemma full (hs : S ∈ G) : P.Loaded (world G p) S := by
  intro j hj x i hi
  exact mem_biUnion.mpr ⟨S,hs,mem_product.mpr ⟨mem_product.mpr ⟨mem_singleton_self _,
    mem_product.mpr ⟨hj,P.pin_mem ..⟩⟩,mem_range.mpr (Shell.band_end hj hi)⟩⟩

end Plan

end Erdos749.Cedar
