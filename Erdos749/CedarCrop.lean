import Erdos749.CedarMoment

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e h i j k m n r s R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x y t z : Tape p} {g : ℕ → ZMod p}
  {f f' : Table p} {B : Finset (Address p)} {G : Finset (Shell c)} {P : Plan c}

/-! Only a suffix of length O(stride² · s) is needed in the union
bound. Coarse raw checks do not cross the common cut. -/

namespace Plan

variable (P : Plan c)

lemma crop_raw (x : Tape p) (hc : Cut S k) (ha : a ≤ k) (hn : S.n ≤ n)
    (hi : k ≤ i) : P.raw S (crop a n x) i = P.raw S x i := by
  by_cases hh : i < S.n
  · obtain ⟨l,hl,he⟩ := Canopy.covered hh
    have hu := hc.after hl he hi
    have hm : l.take (crop a n x) = l.take x :=
      Leaf.take_ext.mpr fun _ hj => crop_eq _ (ha.trans (hu.trans hj.1))
        (hj.2.trans_le ((leaf_all hl).trans hn))
    exact Leaf.take_ext.mp (P.raw_take hl hm) _ he
  · rw [in_words.mp (P.raw_mem _ _) _ (le_of_not_gt hh),
      in_words.mp (P.raw_mem _ _) _ (le_of_not_gt hh)]

lemma crop_pulse (h : Far T S s) (hi : P.pivot T s ≤ i) :
    P.pulse T S g (crop (P.edge T s) S.n t) (crop (P.edge T s) S.n x) i =
      P.pulse T S g t x i := by
  simp only [pulse,signal,Pi.add_apply,Pi.smul_apply,crop_sub,
    P.crop_raw _ (P.bridge h).cut (P.edge_low h) le_rfl hi,
    P.crop_raw _ (P.bridge h).below (P.edge_low h) h.lt.le hi]

lemma crop_pin (_h : Far T S s) {U : Shell c} (hle : T.n ≤ U.n) (hle' : U.n ≤ S.n)
    (hj : j ∈ P.fine U s) (x : Tape p) :
    P.pin U j (crop (P.edge T s) S.n x) = P.pin U j x :=
  P.pin_eq.mpr (fun _ hi he => crop_eq _ ((P.edge_left hle hj).trans hi)
    (he.trans_le ((U.key_le j).trans hle')))

lemma crop_pass (h : Far T S s) (hx : P.Pass T S s g t z x f) :
    P.Pass T S s g (crop (P.edge T s) S.n t) (crop (P.edge T s) S.n z)
      (crop (P.edge T s) S.n x) f := by
  intro i hi
  obtain ⟨ha,he⟩ := P.zone_range h hi
  have hh (U : Shell c) (hle : T.n ≤ U.n) (hle' : U.n ≤ S.n) (x : Tape p) :
      P.rise U (P.fine U s) f (crop (P.edge T s) S.n x) i =
        P.rise U (P.fine U s) f x i := by
    apply P.rise_same
    intro j hj _
    rw [P.crop_pin h hle hle' hj]
  rw [P.dose_eq,P.crop_pulse h ha,crop_sub,hh T le_rfl h.lt.le,hh S h.lt.le le_rfl,
    crop_eq _ ((P.edge_low h).trans ha) he,← P.dose_eq]
  exact hx _ hi

lemma crop_inj (h : Far T S s) (hu : P.Input T s X) :
    Set.InjOn (crop (p:=p) (P.edge T s) S.n) X := by
  intro x hx y hy he
  apply word_ext (hu.words hx) (hu.words hy)
  intro i hi
  rcases lt_or_ge i (P.pivot T s) with ha|ha
  · exact initial_eq.mp (hu.same _ hx _ hy) i ha
  · have hh := (P.edge_low h).trans ha
    rw [← crop_eq x hh (hi.trans h.lt),he,crop_eq y hh (hi.trans h.lt)]

end Plan

end Erdos749.Cedar
