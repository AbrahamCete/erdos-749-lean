import Erdos749.CanopyRaw

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t z : Tape p}

lemma initial_eq {a : ℕ} : clip 0 a x = clip 0 a y ↔ ∀ i < a, x i = y i := by
  simp only [clip_eq, zero_add]

lemma rightmost (h : Cut S a) (ha : 0 < a) (hn : a ≤ S.n) :
    ∃ u ∈ S.before a, u.stop = a ∧ Cut S u.a ∧ S.before a = insert u (S.before u.a) := by
  obtain ⟨u, hu, hi⟩ := covered (show a-1 < S.n by omega)
  have he : u.a < a := by have := hi.1; omega
  have hh : u.stop = a := by have := h _ hu he; have := hi.2; omega
  have hc : Cut S u.a := by
    intro l hl hh'
    by_contra! h'
    have hne : l ≠ u := fun h'' => hh'.ne (congrArg Leaf.a h'')
    exact hne (S.apart hl hu ⟨hh'.le, h'⟩ (in_leaves.mp hu).1.left)
  refine ⟨u, before_iff.mpr ⟨hu, he⟩, hh, hc, ?_⟩
  ext l
  simp only [before_iff, mem_insert]
  constructor
  · rintro ⟨hl, ha⟩
    by_cases hlt : l.a < u.a
    · exact Or.inr ⟨hl, hlt⟩
    · exact Or.inl (S.apart hl hu (in_leaves.mp hl).1.left ⟨by omega, by omega⟩)
  · rintro (rfl | ⟨hl, ha⟩)
    · exact ⟨hu, he⟩
    · exact ⟨hl, ha.trans he⟩

/-- Count a triangular system of leaf restrictions in spatial order. -/
theorem serial {w : Leaf → ℕ} (h : Cut S a) (hn : a ≤ S.n)
    (ht : ∀ u ∈ S.before a, ∀ V ⊆ W, Fixed V (clip 0 u.a) → (V.image u.take).card ≤ w u) :
    (W.image (clip 0 a)).card ≤ ∏ u ∈ S.before a, w u := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    by_cases ha : 0 < a
    · obtain ⟨u, hu, he, hc, hb⟩ := rightmost h ha hn
      have hh := (before_iff.mp hu).2
      have hx : u ∉ S.before u.a := fun h => (before_iff.mp h).2.false
      rw [hb, prod_insert hx, mul_comm]
      have hp := ih u.a hh hc (hh.le.trans hn) (fun l hl =>
        ht _ (before_iff.mpr ⟨(before_iff.mp hl).1, (before_iff.mp hl).2.trans hh⟩))
      apply bind hp
      intro V hv hf
      have hb' : (V.image (clip 0 a)).card ≤ w u * 1 := by
        apply bind (ht _ hu V hv hf)
        intro Z hz hz'
        apply Fixed.one
        intro x hx y hy
        apply initial_eq.mpr
        intro i hi
        rcases lt_or_ge i u.a with h' | h'
        · exact initial_eq.mp (hf _ (hz hx) _ (hz hy)) i h'
        · exact Leaf.take_ext.mp (hz' _ hx _ hy) i ⟨h', by omega⟩
      simpa using hb'
    · have h0 : a = 0 := by omega
      subst a
      have he : S.before 0 = ∅ := by ext; simp [before_iff]
      rw [he, prod_empty]
      exact Fixed.one fun _ _ _ _ => initial_eq.mpr (by simp)

def fare (T : Shell c) (u : Leaf) := if u ∈ T.leaves then 2 else 2 ^ c.H

lemma Frame.fee (h : Frame T S d a) (hc : Curve c.limit g) (hp : 2 < p)
    (hu : u ∈ S.before a)
    (hm : ∀ l ∈ T.leaves, l.Inside u → Hold T S g t W l) :
    (W.image u.take).card ≤ fare T u := by
  obtain ⟨hu', ha⟩ := before_iff.mp hu
  have hb := (in_leaves.mp hu').1.pos
  unfold fare
  split
  next hl => exact hc.two hp hb ((hm _ hl u.self).duet_eq hl hu' u.self)
  next hl =>
    obtain ⟨s, hs, hf, -, he⟩ := h.change (altered_iff.mpr ⟨hu, hl⟩)
    have hd : u.b / s ≤ c.H := by
      apply Nat.le_of_mul_le_mul_right _ hf.power.pos
      rw [Nat.div_mul_cancel hf.step]
      exact hf.width
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hd)
    apply hc.price hp hf.power.dyad (Nat.mul_div_cancel' hf.step)
      (hd.trans c.hm) hb T.apart (fun _ hl hv => h.grid hl hv hs hf he) (t := t)
    · intro x _ y _ i hi _
      obtain ⟨l, hl, hh⟩ := covered (hi.2.trans_le ((h.cut _ hu' ha).trans h.stop))
      exact ⟨l, hl, refines h.le hl hu' hh hi, hh⟩
    · exact fun _ hl hv => (hm _ hl hv).duet_eq hl hu' hv

def Config.prefixBound (c : Config) := 2 ^ (c.leaves + 8*c.H)

lemma Frame.budget (h : Frame T S d a) :
    (∏ u ∈ S.before a, fare T u) ≤ c.prefixBound := by
  have hh (u : Leaf) (hu : u ∈ S.before a) :
      fare T u ≤ 2 * (if u ∈ altered T S a then 2 ^ c.H else 1) := by
    simp only [fare, altered_iff, hu, true_and]
    split <;> simp_all
  apply (prod_le_prod hh).trans
  rw [prod_mul_distrib, prod_const, ← prod_filter, prod_const]
  have he : (S.before a).filter (· ∈ altered T S a) = altered T S a := by
    ext; simp [altered_iff]
  have hn := (card_le_card (filter_subset (fun l => l.a < a) S.leaves)).trans S.census
  rw [he, ← pow_mul, ← pow_add, Config.prefixBound, mul_comm c.H]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add hn (Nat.mul_le_mul_right _ h.eight))

theorem Frame.charge (h : Frame T S d a) (hc : Curve c.limit g) (hp : 2 < p)
    (ht : ∀ u ∈ S.before a, ∀ V ⊆ W, Fixed V (clip 0 u.a) →
      ∀ l ∈ T.leaves, l.Inside u → Hold T S g t V l) :
    (W.image (clip 0 a)).card ≤ c.prefixBound :=
  (serial h.cut (h.stop.trans h.le)
    (fun u hu V hv hf => h.fee hc hp hu (ht u hu V hv hf))).trans h.budget

end Erdos749.Canopy
