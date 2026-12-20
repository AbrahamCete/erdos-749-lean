import Erdos749.RelayRaw

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

namespace Frames
variable (a : Frames) {k l p q : ℕ} {s : a.Region} {i : Fin a.m}

lemma stock_in {r : ℕ} (hr : r ∈ a.stock k i) : r ∈ a.clock.s.shell (a.cycles k i) :=
  a.clock.bins_sub _ (a.slice_mem hr)

def options (k l : ℕ) (i : Fin a.m) (p q : ℕ) :=
  (a.stock k i ×ˢ a.stock l i).filter fun z =>
    a.clock.s.aligned (a.cycles l i) p q z.1 z.2

lemma close_products {u v : ℕ} (hp : p ∈ a.stock k i) (hq : q ∈ a.stock l i)
    (hu : u ∈ a.stock k i) (hv : v ∈ a.stock l i)
    (he : a.clock.s.aligned (a.cycles l i) p q u v) :
    p*q ≤ u*v + a.clock.s.width (a.cycles k i) (a.cycles l i) := by
  replace hp := a.stock_in hp
  replace hq := a.stock_in hq
  replace hu := a.stock_in hu
  replace hv := a.stock_in hv
  have h1 := a.clock.s.selected (a.cycles k i)
  have h2 := a.clock.s.selected (a.cycles l i)
  exact a.clock.s.product_close he (h1.prime _ hp).pos (h2.prime _ hq).pos
    (h1.prime _ hu).pos (h2.prime _ hv).pos (h1.size _ hp) (h2.size _ hq)
    (h1.common _ hp _ hu) (h2.common _ hq _ hv)

lemma product_inj {x y : ℕ × ℕ} (hl : l < k) (hx : x ∈ a.stock k i ×ˢ a.stock l i)
    (hy : y ∈ a.stock k i ×ˢ a.stock l i) (h : x.1*x.2 = y.1*y.2) : x = y := by
  obtain ⟨hp,hq⟩ := mem_product.mp hx
  obtain ⟨hu,hv⟩ := mem_product.mp hy
  rcases a.clock.s.swapped (mem_product.mpr ⟨a.stock_in hp,a.stock_in hq⟩)
    (mem_product.mpr ⟨a.stock_in hu,a.stock_in hv⟩) h with he|he
  · exact he
  · have hh : x.1 = y.2 := congrArg Prod.fst he
    rw [hh] at hp
    exact (hl.ne (a.unique_time hv hp)).elim

lemma thin_width (hl : l < k) (hq : q ∈ a.stock l i) :
    2 * a.clock.s.width (a.cycles k i) (a.cycles l i) + 1 ≤
      2^(a.e*(a.cycles k i-a.cycles l i)) := by
  let s := a.clock.s
  let U := a.cycles k i
  let V := a.cycles l i
  have hh : 16 ≤ V := by
    have := (a.clock.s.selected V).late _ (a.stock_in hq)
    unfold Tagged.Scheme.start at this
    omega
  have h : V ≤ U := a.ordered_clock hl.le
  let w := s.width U V
  have hw : w * 2^(a.h*V) ≤ 2*2^(a.e*(U+V)) := by
    have ht := Nat.div_mul_le_self (2*s.P U*s.P V) (s.D^V)
    change w * s.D^V ≤ 2*s.P U*s.P V at ht
    rw [Tagged.Scheme.P,Tagged.Scheme.P,mul_assoc,← pow_add,← mul_add,s.D_power] at ht
    exact ht
  change 2*w+1 ≤ 2^(a.e*(U-V))
  by_cases hw0 : w = 0
  · rw [hw0]; simp; exact Nat.one_le_pow _ 2 (by decide)
  have hf : 2*w+1 ≤ 4*w := by omega
  apply hf.trans
  apply le_of_mul_le_mul_right _ (show 0 < 2^(a.h*V) by positivity)
  rw [mul_assoc, ← pow_add]
  apply le_trans (Nat.mul_le_mul_left 4 hw)
  rw [← mul_assoc,show (4:ℕ)*2 = 2^3 by decide, ← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold Frames.h
  have hc : U - V + V = U := Nat.sub_add_cancel h
  linarith only [congrArg (a.e * ·) hc,hh]

lemma option_count (hl : l < k) (hp : p ∈ a.stock k i) (hq : q ∈ a.stock l i) :
    (a.options k l i p q).card ≤ 2^(a.e*(a.cycles k i-a.cycles l i)) := by
  let w := a.clock.s.width (a.cycles k i) (a.cycles l i)
  let T := Icc (p*q-w) (p*q+w)
  have hc : (a.options k l i p q).card ≤ T.card := by
    apply card_le_card_of_injOn (fun z => z.1*z.2)
    · intro z hz
      obtain ⟨hz,he⟩ := mem_filter.mp hz
      obtain ⟨hu,hv⟩ := mem_product.mp hz
      have := a.close_products hp hq hu hv he
      have := a.close_products hu hv hp hq he.flip
      unfold T w
      apply mem_Icc.mpr
      dsimp only
      omega
    · intro x hx y hy he
      exact a.product_inj hl (mem_filter.mp hx).1 (mem_filter.mp hy).1 he
  have := a.thin_width hl hq
  apply hc.trans
  rw [show T.card = _ from Nat.card_Icc _ _]
  unfold w
  omega

end Frames

end Erdos749.Relay
