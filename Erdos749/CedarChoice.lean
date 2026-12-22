import Erdos749.CedarRelease

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e h i j k m n r s R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x y t z : Tape p} {g : ℕ → ZMod p}
  {f f' : Table p} {B : Finset (Address p)} {G : Finset (Shell c)} {P : Plan c}

/-! Count possible new inputs *for each fixed reset table*. At a
reused pair of keys the two old contributions need not be separately
prescribed by old successes. They are fixed once the table is fixed. -/

namespace Plan

variable (P : Plan c) {σ : P.Kind T S s Y}

lemma free_eq (hx : P.record T S s Y t x = σ) (hy : P.record T S s Y t y = σ)
    (hx' : P.Free σ t z x g f) (hy' : P.Free σ t z y g f)
    (hi : i ∈ Ico (P.pivot T s) T.n) (hn : ¬ P.New σ i) :
    P.pulse T S g t x i = P.pulse T S g t y i := by
  have he := (hx' i hi hn).trans (hy' i hi hn).symm
  have hh : ∑ j ∈ P.gates T S s, P.fee T S t x f i j =
      ∑ j ∈ P.gates T S s, P.fee T S t y f i j :=
    sum_congr rfl fun _ hj => P.known hx hy hn hj
  rwa [dose,dose,hh,add_left_inj] at he

theorem choice (h : Far T S s) (hc : P.Valid g)
    (hu : P.Input T s X) (hw : W ⊆ X) (he : ∀ x ∈ W, P.record T S s Y t x = σ)
    (hz : ∀ x ∈ W, P.Free σ t z x g f) :
    W.card ≤ p^(P.vacant σ).card * (2^c.limit * p^(s-s/2)) := by
  have hp := (Fact.out : p.Prime).pos
  by_cases hn : s ≤ 2*T.n
  · apply count_bind (keep_bound (P.vacant σ) W)
    intro V hv hf
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos hp _))
    apply (hc.fit h hn).tail t V (hv.trans (hw.trans hu.words))
    intro l hl
    by_cases hh : Fixed V l.take
    · exact .inl hh
    unfold Fixed at hh; push Not at hh
    obtain ⟨x,hx,y,hy,hxy⟩ := hh
    rw [Ne,Leaf.take_ext] at hxy; push Not at hxy
    obtain ⟨i,hi,he'⟩ := hxy
    have ha : P.pivot T s ≤ i := le_of_not_gt fun h' => he'
      (initial_eq.mp (hu.same x (hw (hv hx)) y (hw (hv hy))) i h')
    have hn' : ¬ P.New σ i := by
      intro hi'
      have hi'' : i ∈ P.vacant σ := mem_filter.mpr
        ⟨mem_Ico.mpr ⟨ha,hi.2.trans_le (leaf_all hl)⟩,hi'⟩
      exact he' (by simpa [keep,hi''] using congrFun (hf x hx y hy) i)
    right
    intro x hx y hy
    apply Leaf.take_ext.mpr
    intro j hj
    have hh := ((P.bridge h).below.after hl hi ha).trans hj.1
    exact P.free_eq (he _ (hv hx)) (he _ (hv hy)) (hz _ (hv hx)) (hz _ (hv hy))
      (mem_Ico.mpr ⟨hh,hj.2.trans_le (leaf_all hl)⟩) (fun h' => hn' (P.carried h hl hj h' hi))
  · have hh := card_le_card (hw.trans hu.words)
    rw [words_card] at hh
    exact hh.trans (((Nat.pow_le_pow_right hp (show T.n ≤ s-s/2 by omega)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 2) _))).trans
      (Nat.le_mul_of_pos_left _ (pow_pos hp _)))

end Plan

lemma transpose {A D : Type} (X : Finset A) (V : Finset D) (G : A → D → Prop)
    (h : ∀ f ∈ V, (X.filter fun x => G x f).card ≤ k) :
    (∑ x ∈ X, (V.filter (G x)).card) ≤ V.card*k := by
  have he : (∑ x ∈ X, (V.filter (G x)).card) = ∑ f ∈ V, (X.filter fun x => G x f).card := by
    simp_rw [card_filter]
    rw [sum_comm]
  rw [he]
  simpa only [smul_eq_mul] using sum_le_card_nsmul _ _ _ h

end Erdos749.Cedar
