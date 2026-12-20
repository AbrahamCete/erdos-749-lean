import Erdos749.DuetRisk

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Duet

namespace Plan
variable (a : Plan) {p k l J N : ℕ} {R : Row p} {x : Link}


def cuts (R : Row p) (J k : ℕ) (σ : a.Paint N) :=
  (Ico J k).biUnion fun l => (a.bad R k l σ).image Prod.fst

theorem painting (hp : 2^a.D ≤ p) (hs : a.start ≤ J)
    (h : ∀ k ≥ J, k ≤ N → ∀ l ∈ Ico J k, a.kit.Ready R k l) :
    ∃ σ : a.Paint N, ∀ k ≥ J, k ≤ N → ∀ l ∈ Ico J k, a.Pass R k l σ := by
  have hh : ∀ k ≥ J, k ≤ N → ∀ l ∈ Ico J k,
      Risk (univ : Finset (a.Paint N)) (2^(2*k)) (a.Pass R k l) := by
    intro k hk hN l hl
    exact a.pass_risk hp hN (hs.trans (mem_Ico.mp hl).1) (mem_Ico.mp hl).2 (h k hk hN l hl)
  obtain ⟨σ,_,hσ⟩ := lottery (F := fun k l => a.Pass R k l) univ_nonempty
    (a.pos_total.trans_le (a.start_le.trans hs)) hh
  exact ⟨σ,hσ⟩

variable {σ : a.Paint N}

lemma retained (hk : a.start ≤ k) (h : ∀ l ∈ Ico J k, a.Pass R k l σ) :
    (univ : Finset (a.Colours k)).card*2^(a.net*k) ≤ (a.kit.full k \ a.cuts R J k σ).card := by
  have hd : (a.cuts R J k σ).card*2^(3*k) ≤ k*2^(a.kit.rate*k) := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [Finset.sum_mul]
    apply (sum_le_sum (s := Ico J k) (fun l hl =>
      (Nat.mul_le_mul_right _ card_image_le).trans (h l hl))).trans
    rw [sum_const,smul_eq_mul,Nat.card_Ico]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h₀ := a.pos_total.trans_le (a.start_le.trans hk)
  have he : 2*(a.cuts R J k σ).card ≤ 2^(a.kit.rate*k) := by
    apply le_of_mul_le_mul_left _ h₀
    rw [← mul_assoc,mul_comm (k*2)]
    apply le_trans _ hd
    apply Nat.mul_le_mul_left
    have := Nat.lt_two_pow_self (n := k)
    rw [← show k+k+k = 3*k by omega,pow_add,pow_add]
    nlinarith
  have hb : 2*((univ : Finset (a.Colours k)).card*2^(a.net*k)) ≤ 2^(a.kit.rate*k) := by
    rw [card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
      ← pow_add,mul_comm,← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    have hs : a.width + 5 ≤ a.e := a.slack
    have hh : a.width + a.net + 1 = a.kit.rate := by
      change a.width + (a.e - (a.width+4)) + 1 = a.e-3
      omega
    rw [← hh,add_mul,add_mul,one_mul]
    omega
  have hh := card_le_card_sdiff_add_card (s := a.kit.full k) (t := a.cuts R J k σ)
  rw [a.kit.supply hk] at hh
  omega

structure Chosen (R : Row p) (J k : ℕ) (σ : a.Paint N) (S : Finset Word) : Prop where
  sub : S ⊆ a.kit.full k
  many : 2^(a.net*k) ≤ S.card
  paint : ∃ j, ∀ u ∈ S, a.colour σ k u = j ∧ u ∉ a.cuts R J k σ

lemma choose_words (hk : a.start ≤ k) (h : ∀ l ∈ Ico J k, a.Pass R k l σ) :
    ∃ S, a.Chosen R J k σ S := by
  obtain ⟨j,_,hj⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun u _ => mem_univ (a.colour σ k u)) univ_nonempty (a.retained hk h)
  exact ⟨_,fun _ hu => (mem_sdiff.mp (mem_filter.mp hu).1).1,hj,j,
    fun _ hu => ⟨(mem_filter.mp hu).2,(mem_sdiff.mp (mem_filter.mp hu).1).2⟩⟩

lemma mixed {X Y : Finset Word} (hJ : a.start ≤ J) (hl : l ∈ Ico J k)
    {σ : a.Paint N} (hX : a.Chosen R J k σ X) (hY : a.Chosen R J l σ Y)
    (hx : x ∈ X ×ˢ Y) : (fibre R k l (X ×ˢ Y) x).card ≤ a.g := by
  have ht := (mem_Ico.mp hl).2
  obtain ⟨j,hs⟩ := hX.paint
  obtain ⟨r,hv⟩ := hY.paint
  have hw : X ×ˢ Y ⊆ a.kit.whole k l := product_subset_product hX.sub hY.sub
  let z := a.kit.replace k l x
  have hz : z ∈ a.kit.pool k l := a.kit.in_pool (hw hx)
  by_cases hu : z ∈ repeaters R k l (a.kit.pool k l)
  · have hb : (a.tally R k l σ z).card ≤ a.g := by
      by_contra! h
      have hh := hs _ (mem_product.mp hx).1
      have hr : σ ∈ a.riskAt N R k l z := mem_filter.mpr ⟨mem_univ _,h⟩
      exact hh.2 (mem_biUnion.mpr ⟨l,hl,mem_image.mpr ⟨z,mem_filter.mpr ⟨hu,hr⟩,rfl⟩⟩)
    apply le_trans _ hb
    apply card_le_card_of_injOn (a.kit.replace k l)
    · intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨a.kit.in_pool (hw hy),
        a.kit.replace_same (hJ.trans (mem_Ico.mp hl).1) ht (hw hx) (hw hy) he⟩,
          a.same_line (hJ.trans (mem_Ico.mp hl).1) (hw hy) (hw hx)
            ((hs _ (mem_product.mp hy).1).1.trans (hs _ (mem_product.mp hx).1).1.symm)
            ((hv _ (mem_product.mp hy).2).1.trans (hv _ (mem_product.mp hx).2).1.symm)⟩
    · intro y hy v hv he
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      obtain ⟨hv,hv'⟩ := mem_filter.mp hv
      exact a.kit.vertical (hw hy) (hw hv) (hy'.symm.trans hv') (by have h := congrArg Prod.fst he; exact h)
  · have hs' : fibre R k l (X ×ˢ Y) x ⊆ {x} := by
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      have hh : z = a.kit.replace k l y := by
        by_contra hn
        exact hu (mem_filter.mpr ⟨hz,_,a.kit.in_pool (hw hy),
          a.kit.replace_same (hJ.trans (mem_Ico.mp hl).1) ht (hw hx) (hw hy) he,hn⟩)
      exact mem_singleton.mpr (a.kit.vertical (hw hx) (hw hy) he (by have h := congrArg Prod.fst hh; exact h)).symm
    exact (card_le_card hs').trans (by rw [card_singleton]; exact a.many)

end Plan

end Erdos749.Duet
