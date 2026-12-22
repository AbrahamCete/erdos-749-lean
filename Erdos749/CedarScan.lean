import Erdos749.CedarAnchor

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x' y' : Tape p}

/-! Finite-field coordinates adapted to the *labelled* tower.
Orchard gives the columns for each individual finite extension. -/

def strut (p : ℕ) [Fact p.Prime] (q : Rod) (hk : 2 ≤ k) : Fin k → Sky p :=
  (spanning p q.pos (show 0 < k by omega)).choose

lemma strut_mem (p : ℕ) [Fact p.Prime] (q : Rod) (hk : 2 ≤ k) (i : Fin k) :
    strut p q hk i ∈ cell p (k*q.size) := by
  rw [mul_comm]
  exact (spanning p q.pos (show 0 < k by omega)).choose_spec.1 i

lemma strut_onto (q : Rod) (hk : 2 ≤ k) (v : Sky p) (h : v ∈ cell p (k*q.size)) :
    ∃ t : Fin k → cell p q.size, ∑ i, strut p q hk i * (t i : Sky p) = v := by
  rw [mul_comm] at h
  exact (spanning p q.pos (show 0 < k by omega)).choose_spec.2 v h

def scan : Rod → Tape p → Sky p
  | .dot, x => prime p (x 0)
  | .node k hk q,x => ∑ i : Fin k, strut p q hk i * scan q (clip (q.size*i.val) q.size x)

lemma scan_add (q : Rod) (x y : Tape p) : scan q (x+y) = scan q x+scan q y := by
  induction q generalizing x y with
  | dot => simp [scan]
  | node k hk q ih =>
    rw [scan,scan,scan,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [clip_add,ih,mul_add]

@[simp] lemma scan_zero (q : Rod) : scan q (0 : Tape p) = 0 := by
  simpa using scan_add q (0 : Tape p) 0

lemma scan_sub (q : Rod) (x y : Tape p) : scan q (x-y) = scan q x-scan q y := by
  rw [eq_sub_iff_add_eq,← scan_add,sub_add_cancel]

lemma clip_smul (a d : ℕ) (g : ZMod p) (x : Tape p) :
    clip a d (g • x) = g • clip a d x := by
  ext i
  by_cases hi : i < d <;> simp [clip,pad,hi]

lemma scan_smul (q : Rod) (g : ZMod p) (x : Tape p) :
    scan q (g • x) = prime p g * scan q x := by
  induction q generalizing x with
  | dot => simp [scan,smul_eq_mul]
  | node k hk q ih =>
    rw [scan,scan,mul_sum]
    exact sum_congr rfl fun _ _ => by rw [clip_smul,ih,mul_left_comm]

lemma scan_clip (q : Rod) (x : Tape p) : scan q (clip 0 q.size x) = scan q x := by
  cases q with
  | dot => rw [scan,scan,Rod.size,clip_at _ _ (by decide : 0 < 1),zero_add]
  | node k hk q =>
    rw [scan,scan]
    refine sum_congr rfl fun i _ => ?_
    have he := (multiple (a:=q.size) i.isLt).trans_eq (mul_comm ..)
    rw [Rod.size,clip_clip _ he,zero_add]

lemma scan_mem (q : Rod) (x : Tape p) : scan q x ∈ cell p q.size := by
  induction q generalizing x with
  | dot => exact in_cell.mpr (prime_fixed _)
  | node k hk q ih =>
    rw [scan,Rod.size]
    exact Subfield.sum_mem _ (fun i _ => (cell p _).mul_mem (strut_mem p q hk i)
      (cell_grow (dvd_mul_left _ _) (ih _)))

lemma scan_onto (q : Rod) {v : Sky p} (h : v ∈ cell p q.size) :
    ∃ x ∈ words p q.size, scan q x = v := by
  induction q generalizing v with
  | dot =>
    obtain ⟨t,rfl⟩ := cell_one _ h
    exact ⟨clip 0 1 (fun _ => t),clip_mem _ _ _,by rw [← Rod.size.eq_1,scan_clip,scan]⟩
  | node k hk q ih =>
    obtain ⟨t,ht⟩ := strut_onto q hk v h
    choose X hX he using fun i => ih (t i).property
    refine ⟨Orchard.join q.size X,?_,?_⟩
    · rw [Rod.size,mul_comm]
      exact join_mem q.pos X
    · rw [scan,← ht]
      exact sum_congr rfl fun i _ => by rw [clip_join q.pos,scan_clip,he]

lemma scan_inj (q : Rod) (hx : x' ∈ words p q.size) (hy : y' ∈ words p q.size)
    (h : scan q x' = scan q y') : x' = y' := by
  obtain ⟨fi,hc⟩ := cell_size p q.pos
  let f : words p q.size → cell p q.size := fun x => ⟨scan q x,scan_mem _ _⟩
  have hs : Function.Surjective f := by
    intro z
    obtain ⟨u,hu,he⟩ := scan_onto q z.property
    exact ⟨⟨u,hu⟩,Subtype.ext he⟩
  obtain ⟨e⟩ : Nonempty (words p q.size ≃ cell p q.size) := Finite.card_eq.mp
    (by rw [Nat.card_eq_fintype_card,Fintype.card_coe,words_card,hc])
  exact congrArg Subtype.val ((Finite.injective_iff_surjective_of_equiv e).mpr hs
    (show f ⟨x',hx⟩ = f ⟨y',hy⟩ from Subtype.ext h))

lemma scan_iff : scan q x' = scan q y' ↔ ∀ i < q.size, x' i = y' i := by
  rw [← scan_clip q x',← scan_clip q y']
  constructor
  · intro h
    simpa using clip_eq.mp (scan_inj q (clip_mem _ _ _) (clip_mem _ _ _) h)
  · intro h
    exact congrArg _ (clip_eq.mpr (by simpa using h))

def parabola (q : Rod) (x : Tape p) := (scan_onto q
  ((cell p _).pow_mem (scan_mem q x) 2)).choose

lemma parabola_mem (q : Rod) (x : Tape p) : parabola q x ∈ words p q.size :=
  (scan_onto q ((cell p _).pow_mem (scan_mem q x) 2)).choose_spec.1

lemma parabola_read (q : Rod) (x : Tape p) : scan q (parabola q x) = scan q x ^ 2 :=
  (scan_onto q ((cell p _).pow_mem (scan_mem q x) 2)).choose_spec.2

lemma parabola_eq (h : ∀ i < q.size, x' i = y' i) : parabola q x' = parabola q y' :=
  scan_inj q (parabola_mem ..) (parabola_mem ..)
    (by rw [parabola_read,parabola_read,scan_iff.mpr h])

end Erdos749.Cedar
