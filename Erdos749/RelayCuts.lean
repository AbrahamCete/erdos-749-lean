import Erdos749.RelaySelection

open Finset Real AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

namespace Plan
variable (a : Plan) {p k l L : ℕ} {R : Row p} {τ : Word → Word}

def candidates (R : Row p) (k l : ℕ) (τ : Word → Word) (x : Link) :=
  (fibre R k l (a.layers k l) x).filter fun y =>
    a.Near k l → a.tag y.1 = τ (a.lead y.1)
def rejects (R : Row p) (k l : ℕ) (τ : Word → Word) :=
  (a.layers k l).filter fun x => l < a.time k ∧ a.g+1 ≤ (a.candidates R k l τ x).card
def key (s : a.Region) (k : ℕ) (x : a.core.Label) := a.core.raw k (a.core.cut s x)
def lost (R : Row p) (k l : ℕ) (τ : Word → Word) :=
  (a.core.labels univ k).filter (fun x =>
    a.key (a.region k l) k x ∈ (a.rejects R k l τ).image (fun y => a.lead y.1))
def discarded (R : Row p) (L k : ℕ) (τ : Word → Word) :=
  (Ico L k).biUnion fun l => a.lost R k l τ
def kept (R : Row p) (L k : ℕ) (τ : Word → Word) :=
  a.core.labels univ k \ a.discarded R L k τ

lemma far_sub (R : Row p) (k l) (τ) :
    a.rejects R k l τ ⊆ repeaters R k l (a.layers k l) := by
  intro x hx
  obtain ⟨hx,_,hh⟩ := mem_filter.mp hx
  apply mem_filter.mpr
  refine ⟨hx,?_⟩
  by_contra hn
  have he : a.candidates R k l τ x ⊆ {x} := by
    intro y hy
    obtain ⟨hy,hs⟩ := mem_filter.mp (mem_filter.mp hy).1
    apply mem_singleton.mpr
    exact (by_contra fun h => hn ⟨y,hy,hs,Ne.symm h⟩)
  have := card_le_card he
  rw [card_singleton] at this
  have := a.hg
  omega

lemma reject_price (hf : a.Fits R L k τ) (hl : l ∈ Ico L k) (hr : a.Ready R k l) :
    (a.rejects R k l τ).card * 2^(3*k) ≤ 2^(a.size (a.region k l) k) := by
  by_cases ht : l < a.time k
  · by_cases hn : a.Near k l
    · obtain ⟨_,σ,rfl,hs⟩ := hf
      have hh := hs l hl ht hn
      have he : a.rejects R k l (a.act k σ) ⊆ a.suspects R k l σ := by
        intro x hx
        have eq : a.layers k l = a.shelf k l := by simp [layers,region,hn,shelf]
        obtain ⟨hx,_,hh⟩ := mem_filter.mp hx
        rw [eq] at hx
        refine mem_filter.mpr ⟨hx,hh.trans (card_le_card ?_)⟩
        intro y hy
        obtain ⟨hy,h⟩ := mem_filter.mp hy
        rw [eq] at hy
        exact mem_filter.mpr ⟨hy,h hn⟩
      simp only [region,hn,↓reduceIte]
      exact (Nat.mul_le_mul_right _ (card_le_card he)).trans hh
    · exact (Nat.mul_le_mul_right _ (card_le_card (a.far_sub R k l τ))).trans ((hr ht).2 hn)
  · simp [rejects,ht]

lemma loss (hk : a.start ≤ k) (hf : a.Fits R L k τ) (hl : l ∈ Ico L k)
    (hr : a.Ready R k l) : (a.lost R k l τ).card * 2^(3*k) ≤ 2^(a.rate*a.time k) := by
  let s := a.region k l
  let T := (a.rejects R k l τ).image fun y => a.lead y.1
  have hc : (a.lost R k l τ).card ≤ (T ×ˢ a.core.labels sᶜ k).card := by
    apply card_le_card_of_injOn (fun x => (a.key s k x,a.core.cut sᶜ x))
    · intro x hx
      obtain ⟨hx,h⟩ := mem_filter.mp hx
      exact mem_product.mpr ⟨h,a.core.cut_in hx _⟩
    · intro x hx y hy he
      obtain ⟨he,hc⟩ := Prod.mk.inj he
      have hu := a.core.injective k s (a.core.cut_in (mem_filter.mp hx).1 s)
        (a.core.cut_in (mem_filter.mp hy).1 s) he
      rw [← a.core.cover s x,← a.core.cover s y, hu,hc]
  apply (Nat.mul_le_mul_right _ hc).trans
  rw [card_product,mul_right_comm,a.core.labels_size hk,← show a.core.size s k + a.core.size sᶜ k = a.rate*a.time k from a.core.partition s k,pow_add]
  exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ card_image_le).trans
    (a.reject_price hf hl hr))

lemma keep_size (hk : a.start ≤ k) (hf : a.Fits R L k τ)
    (hr : ∀ l ∈ Ico L k, a.Ready R k l) :
    2^(a.net*k) ≤ (a.kept R L k τ).card := by
  have hd : (a.discarded R L k τ).card*2^(3*k) ≤ k*2^(a.rate*a.time k) := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [Finset.sum_mul]
    apply (sum_le_sum (s := Ico L k) (fun l hl => a.loss hk hf hl (hr l hl))).trans
    rw [sum_const,smul_eq_mul,Nat.card_Ico]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h₀ := (a.init hk).1
  have he : 2*(a.discarded R L k τ).card ≤ 2^(a.rate*a.time k) := by
    apply le_of_mul_le_mul_left _ (show 0 < k by omega)
    rw [← mul_assoc,mul_comm (k*2)]
    apply le_trans _ hd
    apply Nat.mul_le_mul_left
    have := Nat.lt_two_pow_self (n := k)
    rw [← show k+k+k = 3*k by omega,pow_add,pow_add]
    nlinarith
  have hb : 2*2^(a.net*k) ≤ 2^(a.rate*a.time k) := by
    rw [mul_comm,← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by have := a.profit k; omega)
  have hh := card_le_card_sdiff_add_card (s := a.core.labels univ k) (t := a.discarded R L k τ)
  rw [a.core.labels_size hk,show a.core.size univ k = a.rate*a.time k from a.core.size_all k] at hh
  unfold kept
  omega

end Plan

end Erdos749.Relay
