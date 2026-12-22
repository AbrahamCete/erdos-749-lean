import Erdos749.CedarMove

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x' y' : Tape p}

/-! Uniform price for the arbitrary pair of layouts in the short
suffix. Earlier lengths imposing algebraic exclusions are sparse. -/

variable {P : Plan c}

lemma far_unique (h : Far T S s) (h' : Far T S t) : s = t := by
  have hw {s t : ℕ} (h : Far T S s) (h' : Far T S t) : t ≤ s := by
    by_contra! hh
    have hl := h.power.jump h'.power hh
    have hp := (Shell.active_info h'.live).2.2
    have he : S.key t ≤ S.key (c.H*s) := by
      rcases hl.eq_or_lt with he|he
      · rw [he]
      · have := S.key_down h.power.up h'.power he hp;omega
    exact h.last.not_ge (h'.first.trans he)
  exact le_antisymm (hw h' h) (hw h h')

namespace Plan

variable (P : Plan c)

def Suffix (T S : Shell c) (α β : ZMod p) :=
  ∀ (t : Tape p) W, W ⊆ words p T.n →
    (∀ l ∈ T.leaves, Fixed W l.take ∨
      Fixed W (l.take ∘ signal (P.raw T) (P.raw S) α β t)) →
      W.card ≤ 2^c.limit

theorem general (h : Far T S s) (hs : s ≤ 2*T.n) (p : ℕ) [Fact p.Prime] :
    ∃ Z : Finset (Sky p), Z.card ≤ box c.limit ∧ ∀ α β : ZMod p,
      α ≠ 0 → slope α β ∉ Z → P.Suffix T S α β := by
  obtain ⟨F,hF,hF'⟩ := P.whole T T.base.dyad le_rfl p
  obtain ⟨G,hG,-⟩ := P.whole S T.base.dyad (Shell.mono h.lt.le) p
  have hj : Joint (root T.b) ⟨0,T.n⟩ ⟨0,S.n⟩ (P.raw T) (P.raw S) F G :=
    ⟨⟨rfl,Nat.add_le_add_left h.lt.le _⟩,hF,hG⟩
  have hc : F.card ≤ c.limit := by
    have hh := hF.count
    rw [root_size T.base.dyad,mul_comm] at hh
    exact Nat.le_of_mul_le_mul_left ((hh.trans h.lt.le).trans (h.not_tiny hs)) T.bp
  obtain ⟨Z,hZ,hz⟩ := hj.uniform hc
  refine ⟨Z,hZ,fun α β ha he t W hw hm => ?_⟩
  have hh : W.image (Leaf.mk 0 T.n).take = W :=
    (image_congr (g:=id) (fun _ hx => clip_self (hw hx))).trans image_id
  conv_lhs => rw [← hh]
  refine (hz α β ha he t W ?_ ?_).trans (Nat.pow_le_pow_right (by decide) hc)
  · intro x hx i hi _
    exact in_words.mp (hw hx) _ (by simpa [Leaf.stop] using hi)
  · intro f hf
    obtain ⟨l,hl,hh'⟩ := hF' f hf
    exact (hm l hl).imp (fun h x hx y hy => hh' _ _ (h x hx y hy))
      (fun h x hx y hy => hh' _ _ (h x hx y hy))

def cost := c.leaves*box P.L + box c.limit + 1

structure Fit (T S : Shell c) (s : ℕ) (α β : ZMod p) : Prop where
  head : P.Pricing T S (P.pivot T s) α β
  tail : P.Suffix T S α β

lemma fitting (h : Far T S s) (hs : s ≤ 2*T.n) (α : ZMod p) :
    ∃ Z : Finset (Sky p), Z.card ≤ P.cost ∧ ∀ β : ZMod p,
      α ≠ 0 → prime p β ∉ Z → P.Fit T S s α β := by
  obtain ⟨F,hF,hf⟩ := P.charges (P.bridge h) p
  obtain ⟨G,hG,hg⟩ := P.general h hs p
  let Z := insert (prime p (-α)) ((F ∪ G).image (fun a => a * prime p α))
  have hz : Z.card ≤ P.cost :=
    (card_insert_le ..).trans (Nat.add_le_add_right
      (card_image_le.trans ((card_union_le ..).trans (Nat.add_le_add hF hG))) _)
  refine ⟨Z,hz,fun β ha hb => ?_⟩
  have he : α + β ≠ 0 := fun he => hb (mem_insert.mpr (.inl
    (congrArg _ (eq_neg_of_add_eq_zero_right he))))
  have hh : slope α β ∉ F ∪ G := fun h => hb (mem_insert_of_mem
    (mem_image.mpr ⟨_,h,div_mul_cancel₀ _ ((map_ne_zero _).mpr ha)⟩))
  exact ⟨hf α β ha he (fun h => hh (mem_union_left _ h)),
    hg α β ha (fun h => hh (mem_union_right _ h))⟩

end Plan

def elders (c : Config) (n : ℕ) :=
  (range c.M ×ˢ range (c.limit+1)).image fun y => y.1*(n/y.2)

lemma elders_size (c : Config) (n : ℕ) : (elders c n).card ≤ c.M*(c.limit+1) :=
  card_image_le.trans (by simp)

lemma elder (h : Far T S s) (hs : s ≤ 2*T.n) : T.n ∈ elders c S.n := by
  have hh := T.many
  have hd := (T.base.div S.base (Shell.mono h.lt.le)).trans S.divides
  obtain ⟨k,hk⟩ := hd
  have hk' : 0 < k := by
    by_contra! he
    have := S.np
    rw [hk,Nat.eq_zero_of_le_zero he,mul_zero] at this
    omega
  have hu : T.u < c.M := Nat.lt_of_mul_lt_mul_right hh
  have hw := Nat.le_of_mul_le_mul_left (hk.ge.trans (h.not_tiny hs)) T.bp
  exact mem_image.mpr ⟨(T.u,k),mem_product.mpr ⟨mem_range.mpr hu,mem_range.mpr
    (Nat.lt_succ_of_le hw)⟩,by dsimp; rw [hk,Nat.mul_div_cancel _ hk'];rfl⟩

end Erdos749.Cedar
