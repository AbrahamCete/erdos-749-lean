import Erdos749.SplitPrice

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

/-! A common charge calculation for the two different erasure spaces. -/

variable {V : Type}

structure Plan (V : Type) where
  pool : ℕ → Finset V
  word : ℕ → V → ℕ
  mass : ℕ → ℕ
  width : ℕ → ℕ
  live : ℕ → ℕ → Prop

namespace Plan

variable (P : Plan V)

def links (k l : ℕ) := P.pool k ×ˢ P.pool l
def near (k l : ℕ) (u : V × V) :=
  (P.links k l).filter fun v =>
    Shear.aligned l (P.word k u.1) (P.word l u.2) (P.word k v.1) (P.word l v.2)

structure Valid (P : Plan V) : Prop where
  common : ∀ {k}, start ≤ k → ∀ u ∈ P.pool k, ∀ v ∈ P.pool k,
    Shear.radius k (P.word k u) = Shear.radius k (P.word k v)
  inject : ∀ {k}, start ≤ k → ∀ u ∈ P.pool k, ∀ v ∈ P.pool k,
    (∀ i < k, Shear.x i (P.word k u) = Shear.x i (P.word k v)) → u = v
  size : ∀ {k}, start ≤ k → (P.pool k).card ≤ 2^P.mass k
  tube : ∀ {k l}, start ≤ k → start ≤ l → l ≤ k → P.live k l →
    ∀ u ∈ P.links k l, (P.near k l u).card * 2^P.width l ≤ 2^(P.mass k+P.mass l+8)
  price : ∀ {k l}, start ≤ k → start ≤ l → P.live k l → Price P.mass P.width k l

abbrev Family (V : Type) := (V × V) × (V × V) × (V × V)

def separate (T : Family V) :=
  T.1.2 ≠ T.2.1.2 ∧ T.1.2 ≠ T.2.2.2 ∧ T.2.1.2 ≠ T.2.2.2

def tests (k l : ℕ) : Finset (Family V) :=
  ((P.links k l).biUnion fun u =>
    {u} ×ˢ (P.near k l u ×ˢ P.near k l u)).filter fun T => P.live k l ∧ separate T

variable {P} {k l : ℕ} {u v w : V × V}

lemma tests_iff : (u,v,w) ∈ P.tests k l ↔
    u ∈ P.links k l ∧ v ∈ P.near k l u ∧ w ∈ P.near k l u ∧
      P.live k l ∧ separate (u,v,w) := by
  simp only [tests,mem_filter,mem_biUnion,mem_product,mem_singleton]
  constructor
  · rintro ⟨⟨a,ha,he,hv,hw⟩,hd⟩
    change u = a at he
    subst a
    exact ⟨ha,hv,hw,hd⟩
  · rintro ⟨hu,hv,hw,hd⟩
    exact ⟨⟨u,hu,rfl,hv,hw⟩,hd⟩

lemma Valid.candidates (h : P.Valid) (hk : start ≤ k) (hl : start ≤ l) (hkl : l ≤ k)
    (ha : P.live k l) :
    (P.tests k l).card * 2^(2*P.width l) ≤ 2^(3*(P.mass k+P.mass l)+16) := by
  have hm : (P.tests k l).card ≤ ∑ u ∈ P.links k l, (P.near k l u).card^2 := by
    refine (card_filter_le _ _).trans (card_biUnion_le.trans ?_)
    exact sum_le_sum fun u _ => by simp [sq]
  apply le_trans (Nat.mul_le_mul_right _ hm)
  rw [sum_mul]
  have he (u) (hu : u ∈ P.links k l) :
      (P.near k l u).card^2 * 2^(2*P.width l) ≤ (2^(P.mass k+P.mass l+8))^2 := by
    rw [mul_comm 2,pow_mul,← mul_pow]
    exact Nat.pow_le_pow_left (h.tube hk hl hkl ha u hu) _
  apply (sum_le_sum he).trans
  rw [sum_const,smul_eq_mul,links,card_product]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (h.size hk) (h.size hl)))
  rw [← pow_add,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

lemma Valid.cost (h : P.Valid) (hk : start ≤ k) (hl : start ≤ l) (hkl : l ≤ k)
    (ha : P.live k l) :
    (P.tests k l).card * Shear.res l^2 * 2^(6*k) ≤
      2^(P.mass k-20*k) * Shear.res k^2 := by
  have hc := h.candidates hk hl hkl ha
  have hp := h.price hk hl ha
  unfold Price at hp
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (2:ℕ)^(2*P.width l))
  rw [mul_right_comm _ (2^(6*k)),mul_right_comm (P.tests k l).card]
  apply le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
  unfold Shear.res
  simp only [← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by norm_num) (by omega)

end Plan

end Erdos749.Split
