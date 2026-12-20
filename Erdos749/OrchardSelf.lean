import Erdos749.OrchardPair

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t : Tape p}
variable {τ σ : Tape p → Tape p}
variable {V : Finset (Tape p)}

namespace Band

theorem single (h : Band S S g τ σ X Y t W) (hc : Curve c.D g) (hp : 2 < p) :
    W.card ≤ 128 * c.M := by
  let L := S.leaves.filter (fun l => l.stop ≤ S.h)
  let R := S.leaves.filter (fun l => ¬ l.stop ≤ S.h)
  have he : L.card + R.card = S.leaves.card := card_filter_add_card_filter_not _
  have hh : (W.image S.key).card ≤ ∏ _ ∈ L, 2 := by
    apply charge (f := Leaf.take)
    · exact fun _ hl => h.same hc hp (mem_filter.mp hl).1 (.inl (mem_filter.mp hl).2)
    intro x _ y _ heq
    rw [Stage.key_eq]
    intro i hi
    obtain ⟨l, hl, hv⟩ := leaves_cover (hi.trans S.hn)
    have h' := (leaves_cut hl).resolve_right (fun he' => hi.not_ge (he'.trans hv.1))
    exact Leaf.take_ext.mp (heq l (mem_filter.mpr ⟨hl, h'⟩)) _ hv
  suffices W.card ≤ (∏ _ ∈ L, 2) * (∏ _ ∈ R, 2) by
    apply this.trans
    simpa only [prod_const, ← pow_add, he] using S.self_price
  apply count_bind hh
  intro V hv hk
  apply count_charge (f := Leaf.take)
  · exact fun _ hl => (h.subset hv).same hc hp (mem_filter.mp hl).1 (.inr hk)
  intro x hx y hy heq
  apply word_ext (h.word (hv hx)) (h.word (hv hy))
  intro i hi
  rcases lt_or_ge i S.h with hi' | hi'
  · exact Stage.key_eq.mp (hk x hx y hy) _ hi'
  obtain ⟨l, hl, hh'⟩ := leaves_cover hi
  exact Leaf.take_ext.mp (heq l (mem_filter.mpr ⟨hl, (hi'.trans_lt hh'.2).not_ge⟩)) _ hh'

lemma early (h : Band T S g τ σ X Y t W) (hn : Near T S)
    (hc : Curve c.D g) (hp : 2 < p) (hp' : 2 * c.M * c.J ≤ p)
    (hu : u ∈ S.front) (he : u.stop ≤ T.h) :
    (W.image u.take).card ≤ 2 ^ (2 * (twigs T S u).card) := by
  have hh : Hold T S g t W u := h.visible (.inl he) (.inl (he.trans hn.heads))
  have hv := he.trans T.hlt.le
  by_cases hw : u ∈ welds T S
  · obtain ⟨d, r, hd, he', hr, hr', hg⟩ := hn.units hw hu
    apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) hr)
    apply hc.price (t := t) hp hd he' (hr'.trans c.d4) (in_front.mp hu).1.bin.pos
      T.front_apart hg
    · exact fun _ _ _ _ _ hi _ => hn.older hu hv hi
    intro l hl h'
    have h1 := h'.2.trans he
    exact (h.visible (.inl h1) (.inl (h1.trans hn.heads))).duet_eq
      (in_leaves.mpr (.inr hl)) (in_leaves.mpr (.inr hu)) h'
  exact (h.ordered hn hc hp hp' (hn.frozen hu hv hw) hu hh).one.trans (Nat.one_le_pow _ _ (by decide))

theorem head_price (h : Band T S g τ σ X Y t W) (hn : Near T S)
    (hc : Curve c.D g) (hp : 2 < p) (hp' : 2 * c.M * c.J ≤ p) :
    (W.image T.key).card ≤ 16 := by
  let L := S.front.filter (fun l => l.stop ≤ T.h)
  have he : (W.image T.key).card ≤ ∏ u ∈ L, 2 ^ (2 * (twigs T S u).card) := by
    apply charge (f := Leaf.take)
    · exact fun _ hl => h.early hn hc hp hp' (mem_filter.mp hl).1 (mem_filter.mp hl).2
    intro x _ y _ h'
    rw [Stage.key_eq]
    intro i hi
    obtain ⟨l, hl, hv⟩ := front_cover (hi.trans_le (hn.heads.trans S.hlt.le))
    have hh := (hn.cuts_old (in_front.mp hl).1).resolve_right
      (fun he' => hi.not_ge (he'.trans hv.1))
    exact Leaf.take_ext.mp (h' _ (mem_filter.mpr ⟨hl, hh⟩)) _ hv
  rw [prod_pow_eq_pow_sum, ← mul_sum] at he
  exact he.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_left 2 (hn.twig_sum (filter_subset _ _))))

end Band

end Erdos749.Orchard
