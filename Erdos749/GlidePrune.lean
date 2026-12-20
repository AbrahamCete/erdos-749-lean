import Erdos749.GlideRows

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Glide

namespace Plan
variable (a : Plan) {k l : ℕ} {R : a.Matrix}

def cuts (R : a.Matrix) (k : ℕ) :=
  (Ico a.J k).biUnion fun l => (a.lens.triples R k l (a.pool k l)).image Prod.fst

lemma retained (hk : a.J ≤ k) (h : ∀ l ∈ Ico a.J k, a.Ready R k l) :
    2^k * 2^(a.net*k) ≤ (a.full k \ a.cuts R k).card := by
  have hd : (a.cuts R k).card*2^(4*k) ≤ k*(a.full k).card := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [Finset.sum_mul]
    apply (sum_le_sum (s := Ico a.J k) (fun l hl =>
      (Nat.mul_le_mul_right _ card_image_le).trans (h l hl))).trans
    rw [sum_const,smul_eq_mul,Nat.card_Ico]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have hk' : 1 ≤ k := by unfold J at hk; omega
  have he : 2*(a.cuts R k).card ≤ (a.full k).card := by
    apply le_of_mul_le_mul_left _ hk'
    rw [← mul_assoc,mul_comm (k*2)]
    apply le_trans _ hd
    apply Nat.mul_le_mul_left
    have := Nat.lt_two_pow_self (n := k)
    apply le_trans (Nat.mul_le_mul_right 2 this.le)
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hb : 2*(2^k * 2^(a.net*k)) ≤ (a.full k).card := by
    rw [a.supply hk,← pow_add,mul_comm,← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    have h₀ := a.profit hk
    have h₁ := a.total hk
    rw [Nat.sub_mul,mul_add]
    omega
  have hh := card_le_card_sdiff_add_card (s := a.full k) (t := a.cuts R k)
  omega

lemma circle_lt {u : Word} (h : a.J ≤ k) (hu : u ∈ a.full k) :
    (lens a).circle k u < 2^k := by
  have hv := (lens a).half (raw a hu)
  have hk : 4*(a.e+1)+32 ≤ k := (a.large h).2.1
  have hh : 2*k ≤ 2^(k/2) := by
    have hg : k/2-3 < 2^(k/2-3) := Nat.lt_two_pow_self
    rw [show k/2 = k/2-3+3 by omega, pow_add]
    omega
  calc
    _ ≤ ∑ _i ∈ range (2*k), (2^(a.e+1))^2 :=
      sum_le_sum fun i hi => Nat.pow_le_pow_left (hv.1 i (mem_range.mp hi)).le _
    _ ≤ 2^(k/2) * (2^(a.e+1))^2 := by
      rw [sum_const,card_range,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hh
    _ < _ := by
      rw [← pow_mul,← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

structure Chosen (R : a.Matrix) (k : ℕ) (S : Finset Word) : Prop where
  sub : S ⊆ a.full k
  many : 2^(a.net*k) ≤ S.card
  safe : ∀ u ∈ S, u ∉ a.cuts R k
  radius : ∀ u ∈ S, ∀ v ∈ S, a.lens.circle k u = a.lens.circle k v

lemma choose_words (hk : a.J ≤ k) (h : ∀ l ∈ Ico a.J k, a.Ready R k l) :
    ∃ S, a.Chosen R k S := by
  have hh : ∀ u ∈ a.full k \ a.cuts R k, a.lens.circle k u ∈ range (2^k) :=
    fun u hu => mem_range.mpr (a.circle_lt hk (mem_sdiff.mp hu).1)
  have hr : (range (2^k)).Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
  obtain ⟨v,_,hv⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hh hr
    (by rw [card_range]; exact a.retained hk h : (range (2^k)).card * 2^(a.net*k) ≤ _)
  exact ⟨_,fun _ hu => (mem_sdiff.mp (mem_filter.mp hu).1).1,hv,
    fun _ hu => (mem_sdiff.mp (mem_filter.mp hu).1).2,
    fun _ hu _ hw => (mem_filter.mp hu).2.trans (mem_filter.mp hw).2.symm⟩

lemma cap_band {X Y : Finset Word} (hl : l ∈ Ico a.J k)
    (hX : a.Chosen R k X) (hY : a.Chosen R l Y) {x : Link}
    (hx : x ∈ X ×ˢ Y) : (a.lens.group R k l (X ×ˢ Y) x).card ≤ 2 := by
  have hw : X ×ˢ Y ⊆ a.whole k l := product_subset_product hX.sub hY.sub
  refine a.no_triple _ (mem_Ico.mp hl).2 hw (fun y hy => a.full_fits k l _ (hw hy))
    (fun y hy => hY.radius _ (mem_product.mp hx).2 _ (mem_product.mp hy).2) hx ?_
  intro h
  exact hX.safe _ (mem_product.mp hx).1
    (mem_biUnion.mpr ⟨l,hl,mem_image.mpr ⟨a.replace k l x,h,rfl⟩⟩)

end Plan

end Erdos749.Glide
