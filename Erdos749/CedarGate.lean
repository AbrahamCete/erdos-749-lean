import Erdos749.CedarHead

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e h i j k m n r s R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x y t z : Tape p} {g : ℕ → ZMod p}
  {f f' : Table p} {B : Finset (Address p)} {G : Finset (Shell c)} {P : Plan c}

/-! Each test position can see a guard of the earlier length, one
of the later length, or both. Keep all unfixed shifts on both sides. -/

abbrev Gate := Bool × ℕ

namespace Gate

def side (T S : Shell c) (j : Gate) := if j.1 then S else T
def data (t x : Tape p) (j : Gate) := if j.1 then t-x else x
def band (T S : Shell c) (j : Gate) := (j.side T S).band j.2

lemma low (T S : Shell c) (j : Gate) (he : T.n ≤ S.n) : T.n ≤ (j.side T S).n := by
  unfold side; split <;> first | assumption | exact le_rfl

end Gate

namespace Plan

variable (P : Plan c)

def gates (T S : Shell c) (s : ℕ) : Finset Gate :=
  ((P.fine T s).image (Prod.mk false)) ∪ ((P.fine S s).image (Prod.mk true))

def stamp (T S : Shell c) (t x : Tape p) (j : Gate) :=
  P.pin (j.side T S) j.2 (j.data t x)

def zone (T S : Shell c) (s : ℕ) := Ico (P.pivot T s) T.n ∪ S.band s

def fee (T S : Shell c) (t x : Tape p) (f : Table p) (i : ℕ) (j : Gate) :=
  if i ∈ j.band T S then f (P.stamp T S t x j,i) else 0

def dose (T S : Shell c) (s : ℕ) (g : ℕ → ZMod p) (t x : Tape p) (f : Table p)
    (i : ℕ) := P.pulse T S g t x i + ∑ j ∈ P.gates T S s, P.fee T S t x f i j

def Pass (T S : Shell c) (s : ℕ) (g : ℕ → ZMod p) (t z x : Tape p) (f : Table p) :=
  ∀ i ∈ P.zone T S s, P.dose T S s g t x f i = z i

structure Input (T : Shell c) (s : ℕ) (X : Finset (Tape p)) : Prop where
  words : X ⊆ Orchard.words p T.n
  same : Fixed X (clip 0 (P.pivot T s))

lemma gate {j : Gate} : j ∈ P.gates T S s ↔ j.2 ∈ P.fine (j.side T S) s := by
  rcases j with ⟨b,j⟩
  cases b <;> simp [gates,Gate.side]

lemma active {j : Gate} (hj : j ∈ P.gates T S s) : j.2 ∈ (j.side T S).active :=
  (mem_filter.mp (P.gate.mp hj)).1

lemma fresh (h : Far T S s) : (true,s) ∈ P.gates T S s :=
  P.gate.mpr (mem_filter.mpr ⟨h.live,Nat.le_mul_of_pos_left _ P.stride_pos⟩)

lemma gates_bound (T S : Shell c) (s : ℕ) : (P.gates T S s).card ≤ 2*(c.D+3) := by
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add
    (card_image_le.trans ((card_filter_le ..).trans T.num_active))
    (card_image_le.trans ((card_filter_le ..).trans S.num_active)))

lemma stamp_eq {i j : Gate} (h : Far T S s) (he : P.stamp T S t x i = P.stamp T S t y j) :
    i = j := by
  have hn := h.lt
  obtain ⟨a,i⟩ := i; obtain ⟨b,j⟩ := j
  cases a <;> cases b <;>
    simp [stamp,pin,Gate.side,hn.ne,hn.ne.symm] at he ⊢ <;> exact he.1

lemma fee_sum (T S : Shell c) (s : ℕ) (t x : Tape p) (f : Table p) (i : ℕ) :
    (∑ j ∈ P.gates T S s, P.fee T S t x f i j) =
      P.rise T (P.fine T s) f x i + P.rise S (P.fine S s) f (t-x) i := by
  unfold gates
  have hd : Disjoint ((P.fine T s).image (Prod.mk false)) ((P.fine S s).image (Prod.mk true)) := by
    rw [disjoint_left]
    rintro ⟨b,j⟩
    cases b <;> simp
  rw [sum_union hd,sum_image (by intro i _ j _ he;simpa using he),
    sum_image (by intro i _ j _ he;simpa using he)]
  rfl

lemma dose_eq (T S : Shell c) (s : ℕ) (g : ℕ → ZMod p) (t x : Tape p) (f : Table p)
    (i : ℕ) : P.dose T S s g t x f i = P.pulse T S g t x i +
      P.rise T (P.fine T s) f x i + P.rise S (P.fine S s) f (t-x) i := by
  rw [dose,fee_sum,add_assoc]

lemma zone_range (h : Far T S s) (hi : i ∈ P.zone T S s) :
    P.pivot T s ≤ i ∧ i < S.n := by
  rcases mem_union.mp hi with hi|hi
  · exact ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.trans h.lt⟩
  · exact ⟨(P.bridge h).stop.trans (h.past hi),Shell.band_end h.live hi⟩

end Plan

end Erdos749.Cedar
