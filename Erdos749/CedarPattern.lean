import Erdos749.CedarPass

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e h i j k m n r s R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x y t z : Tape p} {g : ℕ → ZMod p}
  {f f' : Table p} {B : Finset (Address p)} {G : Finset (Shell c)} {P : Plan c}

/-! At each active guard, record one representative with that address
among the earlier successful inputs, or the absence of one. -/

namespace Plan

variable (P : Plan c)

abbrev Kind (T S : Shell c) (s : ℕ) (Y : Finset (Tape p)) :=
  ↥(P.gates T S s) → Option ↥Y

def record (T S : Shell c) (s : ℕ) (Y : Finset (Tape p)) (t x : Tape p) : P.Kind T S s Y :=
  fun j => if h : ∃ y : Y, P.stamp T S t x j.val = P.stamp T S t y.val j.val
    then some h.choose else none

def New (σ : P.Kind T S s Y) (i : ℕ) :=
  ∃ j : ↥(P.gates T S s), σ j = none ∧ i ∈ j.val.band T S

def vacant (σ : P.Kind T S s Y) := (Ico (P.pivot T s) T.n).filter (P.New σ)

def alerts (σ : P.Kind T S s Y) := P.vacant σ ∪ S.band s

def Free (σ : P.Kind T S s Y) (t z x : Tape p) (g : ℕ → ZMod p) (f : Table p) :=
  ∀ i ∈ Ico (P.pivot T s) T.n, ¬ P.New σ i → P.dose T S s g t x f i = z i

omit [Fact p.Prime] in
lemma patterns (T S : Shell c) (s : ℕ) (Y : Finset (Tape p)) (hm : Y.card < m) :
    Fintype.card (P.Kind T S s Y) ≤ (m+1)^(2*(c.D+3)) := by
  unfold Kind
  rw [Fintype.card_fun,Fintype.card_option,Fintype.card_coe,Fintype.card_coe]
  exact (Nat.pow_le_pow_left (by omega : Y.card+1 ≤ m+1) _).trans
    (Nat.pow_le_pow_right (by omega) (P.gates_bound ..))

lemma missing {j : ↥(P.gates T S s)} :
    P.record T S s Y t x j = none ↔
      ∀ y ∈ Y, P.stamp T S t x j.val ≠ P.stamp T S t y j.val := by
  unfold record
  split
  next h =>
    obtain ⟨y,hy⟩ := h
    exact ⟨by simp,fun hn => (hn _ y.property hy).elim⟩
  next h => exact ⟨fun _ y hy he => h ⟨⟨y,hy⟩,he⟩,fun _ => rfl⟩

lemma present {j : ↥(P.gates T S s)} {b : ↥Y}
    (h : P.record T S s Y t x j = some b) :
    P.stamp T S t x j.val = P.stamp T S t b.val j.val := by
  unfold record at h
  split at h
  next h' => rw [← Option.some.inj h]; exact h'.choose_spec
  next => contradiction

lemma missing_top (hf : Far T S s) (hu : P.Input T s X) (hy : Y ⊆ X)
    (hx : x ∈ X \ Y) :
    P.record T S s Y t x ⟨(true,s),P.fresh hf⟩ = none := by
  apply P.missing.mpr
  intro y hy' he
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  have hh := hy hy'
  have he' : P.pin S s (t-x) = P.pin S s (t-y) := he
  exact hx' ((P.pin_inj hf (hu.words hx) (hu.words hh) (hu.same _ hx _ hh) he').symm ▸ hy')

variable {σ : P.Kind T S s Y}

omit [Fact p.Prime] in
lemma n_alerts (h : Far T S s) (σ : P.Kind T S s Y) :
    (P.alerts σ).card = s + (P.vacant σ).card := by
  have hd : Disjoint (P.vacant σ) (S.band s) :=
    disjoint_left.mpr fun _ hi hx => (mem_Ico.mp (mem_filter.mp hi).1).2.not_ge (h.past hx)
  rw [alerts,card_union_of_disjoint hd,S.band_card,add_comm]

omit [Fact p.Prime] in
lemma alert_zone (σ : P.Kind T S s Y) : P.alerts σ ⊆ P.zone T S s :=
  union_subset_union (filter_subset _ _) (Subset.refl _)

lemma alert_new (hf : Far T S s) (hu : P.Input T s X) (hy : Y ⊆ X)
    (hx : x ∈ X \ Y) (he : P.record T S s Y t x = σ)
    (hi : i ∈ P.alerts σ) : P.New σ i := by
  rcases mem_union.mp hi with h|h
  · exact (mem_filter.mp h).2
  · exact ⟨⟨(true,s),P.fresh hf⟩,by rw [← he]; exact P.missing_top hf hu hy hx,h⟩

omit [Fact p.Prime] in
lemma carried (h : Far T S s) (hl : l ∈ T.leaves)
    (hi : l.Hit i) (hn : P.New σ i) (hj : l.Hit j) : P.New σ j := by
  obtain ⟨r,hr,hx⟩ := hn
  exact ⟨r,hr,Plan.joint_band (r.val.low T S h.lt.le) (P.active r.property) hl hi hx hj⟩

lemma known (hx : P.record T S s Y t x = σ) (hy : P.record T S s Y t y = σ)
    (hn : ¬ P.New σ i) {j : Gate} (hj : j ∈ P.gates T S s) :
    P.fee T S t x f i j = P.fee T S t y f i j := by
  unfold fee
  split
  next hi =>
    let r : ↥(P.gates T S s) := ⟨j,hj⟩
    cases he : σ r with
    | none => exact (hn ⟨r,he,hi⟩).elim
    | some b =>
      have hw : P.stamp T S t x j = P.stamp T S t y j :=
        (P.present (j:=r) (by rw [hx,he] : P.record T S s Y t x r = some b)).trans
          (P.present (j:=r) (by rw [hy,he] : P.record T S s Y t y r = some b)).symm
      rw [hw]
  next => rfl

end Plan

end Erdos749.Cedar
