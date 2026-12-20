import Erdos749.OrchardChecks

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t : Tape p}
variable {τ σ : Tape p → Tape p}
variable {V : Finset (Tape p)}

structure Band (T S : Stage c) (g : ℕ → ZMod p) (τ σ : Tape p → Tape p)
    (X Y : Finset (Tape p)) (t : Tape p) (W : Finset (Tape p)) : Prop where
  low : ∀ x ∈ W, x ∈ T.valid X
  high : ∀ x ∈ W, t - x ∈ S.valid Y
  fixed : Fixed W (fun x => T.check g τ x + S.check g σ (t - x))

namespace Band

lemma subset (h : Band T S g τ σ X Y t W) (hv : V ⊆ W) : Band T S g τ σ X Y t V :=
  ⟨fun x hx => h.low x (hv hx), fun x hx => h.high x (hv hx), h.fixed.subset hv⟩

lemma word (h : Band T S g τ σ X Y t W) (hx : x ∈ W) : x ∈ words p T.n :=
  (Stage.valid_mem.mp (h.low x hx)).1

lemma above (h : Band T S g τ σ X Y t W) (hx : x ∈ W) (hi : T.n ≤ i) : x i = 0 :=
  in_words.mp (h.word hx) i hi

lemma visible (h : Band T S g τ σ X Y t W)
    (ht : l.stop ≤ T.h ∨ Fixed W T.key) (hs : l.stop ≤ S.h ∨ Fixed W S.key) :
    Hold T S g t W l := by
  intro x hx y hy
  rw [Leaf.take_ext]
  intro i hi
  have hh := h.fixed x hx y hy
  have h1 : T.lift (τ (T.key x)) i = T.lift (τ (T.key y)) i := by
    rcases ht with he | he
    · rw [Stage.lift_low _ (hi.2.trans_le he), Stage.lift_low _ (hi.2.trans_le he)]
    rw [he x hx y hy]
  have h2 : S.lift (σ (S.key (t - x))) i = S.lift (σ (S.key (t - y))) i := by
    rcases hs with he | he
    · rw [Stage.lift_low _ (hi.2.trans_le he), Stage.lift_low _ (hi.2.trans_le he)]
    rw [Stage.key_sub, Stage.key_sub, he x hx y hy]
  have hh' := congrFun hh i
  simp only [Stage.check, Pi.add_apply] at hh' ⊢
  rw [h1, h2] at hh'
  rw [add_add_add_comm, add_add_add_comm (T.raw g y i)] at hh'
  exact add_right_cancel hh'

lemma same (h : Band S S g τ σ X Y t W) (hc : Curve c.D g) (hp : 2 < p)
    (hl : l ∈ S.leaves) (hv : l.stop ≤ S.h ∨ Fixed W S.key) :
    (W.image l.take).card ≤ 2 := by
  by_cases hh : 0 < l.b
  · exact hc.two hp hh ((h.visible hv hv).duet_eq hl hl l.self)
  exact (card_le_card (show W.image l.take ⊆ words p l.b from by
    intro x hx
    obtain ⟨x, -, rfl⟩ := mem_image.mp hx
    exact l.mem x)).trans (by rw [words_card, Nat.eq_zero_of_not_pos hh]; simp)

lemma ordered (h : Band T S g τ σ X Y t W) (hn : Near T S)
    (hc : Curve c.D g) (hp : 2 < p) (hp' : 2 * c.M * c.J ≤ p)
    (ht : l ∈ T.front) (hs : l ∈ S.front) (hh : Hold T S g t W l) :
    Fixed W l.take := by
  intro x hx y hy
  have he := hh.duet_eq (in_leaves.mpr (.inr ht)) (in_leaves.mpr (.inr hs)) l.self
  rcases hc.swap hp (in_front.mp ht).1.bin.pos (he x hx y hy) with h' | h'
  · exact h'
  have hi : l.Hit l.a := ⟨le_rfl, Nat.lt_add_of_pos_right (in_front.mp ht).1.bin.pos⟩
  have h1 := (Stage.valid_mem.mp (h.low _ hx)).2.1 _ ht
  have h2 := (Stage.valid_mem.mp (h.high _ hy)).2.1 _ hs
  exact (hn.signs hp' (h1.symm.trans ((Leaf.take_ext.mp h' _ hi).trans h2))).elim

end Band

end Erdos749.Orchard
