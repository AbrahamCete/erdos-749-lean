import Erdos749.CanopyReset

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t z : Tape p}
variable {f f' : Table p} {J : Finset ℕ}
variable {U : Finset (Tape p)} {B : Finset (Address p)} {V : Finset (Table p)}
variable {r₀ : Pattern p}

def possible (T S : Shell c) (s : ℕ) (g : ℕ → ZMod p) (t z : Tape p)
    (V : Finset (Table p)) (Y : Finset (Tape p)) (x : Tape p) :=
  (past V (Pass T S s g t z) (insert x Y)).Nonempty

lemma possible.fixed (h : Far T S s) (hx : possible T S s g t z V Y x)
    (hy : possible T S s g t z V Y y) (ex : pattern T s Y x = r₀) (ey : pattern T s Y y = r₀)
    (ha : anchor T S s ≤ i) (hi : i < T.n) (hn : i ∉ vacant T s r₀) :
    mixed T S g t x i = mixed T S g t y i := by
  obtain ⟨f, hf⟩ := hx
  obtain ⟨f', hf'⟩ := hy
  have hh := (in_past.mp hf).2
  have hh' := (in_past.mp hf').2
  have he : T.shift (fine T s) f x i = T.shift (fine T s) f' y i := by
    apply Shell.shift_same
    intro j hj hj'
    have hb : j ∉ blue T s r₀ := fun h' => hn (mem_biUnion.mpr ⟨j,h',hj'⟩)
    obtain ⟨hw, hx⟩ := reused ex hj hb
    rw [hx, (reused ey hj hb).2]
    exact Pass.new_lower h (hh _ (mem_insert_of_mem hw)) (hh' _ (mem_insert_of_mem hw)) hj hj'
  have hu := (hh _ (mem_insert_self _ _)).low i ha hi
  have hv := (hh' _ (mem_insert_self _ _)).low i ha hi
  rw [middle, Pi.add_apply, he] at hu
  exact add_right_cancel (hu.trans hv.symm)

def keep (J : Finset ℕ) (x : Tape p) : Tape p := fun i => if i ∈ J then x i else 0

lemma keep_bound (J : Finset ℕ) (W : Finset (Tape p)) : (W.image (keep J)).card ≤ p^J.card := by
  have hu : W.image (keep J) ⊆ tables J (univ : Finset (ZMod p)) := by
    intro y hy
    obtain ⟨x, -, rfl⟩ := mem_image.mp hy
    exact tables_mem.mpr ⟨fun _ _ => mem_univ _, fun _ hi => ite_eq_right hi⟩
  apply (card_le_card hu).trans
  rw [tables_card, card_univ, ZMod.card]

theorem candidate (h : Far T S s) (hc : Curve c.limit g) (hp : 2 < p)
    (hu : Input T S s U) (hw : W ⊆ U)
    (he : ∀ x ∈ W, pattern T s Y x = r₀)
    (hz : ∀ x ∈ W, possible T S s g t z V Y x) :
    W.card ≤ p^(vacant T s r₀).card * (2^c.limit * p^(s-s/2)) := by
  have hp' : 0 < p := by omega
  by_cases hn : s ≤ 2*T.n
  · apply count_bind (keep_bound (vacant T s r₀) W)
    intro X hx hf
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos hp' _))
    apply price (t := t) h.lt.le (h.not_tiny hn) hc hp (hx.trans (hw.trans hu.mem))
    intro x h1 y h2 i hi hne
    obtain ⟨l, hl, hh⟩ := covered hi
    have ha : anchor T S s ≤ i :=
      le_of_not_gt fun h' => hne (initial_eq.mp (hu.same _ (hw (hx h1)) _ (hw (hx h2))) i h')
    have hn' : i ∉ vacant T s r₀ := by
      intro hi
      apply hne
      simpa [keep, hi] using congrFun (hf x h1 y h2) i
    refine ⟨l, hl, hh, ?_⟩
    intro x hx' y hy'
    apply Leaf.take_ext.mpr
    intro j hj
    have h1 := (h.frame.below.after hl hh ha).trans hj.1
    have h2 := hj.2.trans_le (leaf_all hl)
    exact possible.fixed h (hz x (hx hx')) (hz y (hx hy')) (he x (hx hx'))
      (he y (hx hy')) h1 h2 (fun h' => hn' (vacant_leaf hl hj hh h'))
  · have hh := card_le_card (hw.trans hu.mem)
    rw [words_card] at hh
    exact hh.trans (((Nat.pow_le_pow_right hp' (show T.n ≤ s-s/2 by omega)).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (by decide : 0 < 2) _))).trans
      (Nat.le_mul_of_pos_left _ (pow_pos hp' _)))

end Erdos749.Canopy
