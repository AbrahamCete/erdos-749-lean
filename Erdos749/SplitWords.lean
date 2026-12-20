import Erdos749.SplitPlan

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

/-! The auxiliary code is embedded into the very same shear. It is
not an independently recoded word in a smaller row field. -/

variable {k l i : ℕ} {u v z w : Pair}

def raw (u : Pair) (i : ℕ) := digit first i u.1 + digit second i u.2
def subword (k a : ℕ) := index k (fun i => digit second i a)
def joint (k : ℕ) (u : Pair) := index k (raw u)

lemma zeros (i p q : ℕ) :
    (radix first i = Shear.radix i ∧ digit second i p = 0) ∨
    (radix second i = Shear.radix i ∧ digit first i q = 0) := by
  by_cases hi : first i
  · left
    simp [digit,radix,len,second,Nat.mod_one,hi,Shear.radix]
  · right
    simp [digit,radix,len,second,Nat.mod_one,hi,Shear.radix]

lemma raw_lt (u i) : raw u i < Shear.radix i := by
  unfold raw
  have := digit_lt first i u.1
  have := digit_lt second i u.2
  rcases zeros i u.2 u.1 with h|h <;> omega

lemma raw_spec (u : Pair) (hi : i < k) : Shear.x i (joint k u) = raw u i :=
  index_spec (raw_lt u) hi

lemma sub_spec (a : ℕ) (hi : i < k) : Shear.x i (subword k a) = digit second i a :=
  index_spec (fun j => by
    have := raw_lt (0,a) j
    simp only [raw] at this
    omega) hi

lemma raw_split (hi : raw u i + raw v i = raw w i + raw z i) :
    digit first i u.1 + digit first i v.1 = digit first i w.1 + digit first i z.1 ∧
    digit second i u.2 + digit second i v.2 = digit second i w.2 + digit second i z.2 := by
  unfold raw at hi
  by_cases hx : first i
  · simp [digit,radix,len,second,Nat.mod_one,hx] at hi ⊢
    exact hi
  · simp [digit,radix,len,second,Nat.mod_one,hx] at hi ⊢
    exact hi

lemma low_split (hkl : l ≤ k)
    (he : Shear.aligned l (joint k u) (joint l v) (joint k w) (joint l z)) :
    aligned first l u.1 v.1 w.1 z.1 ∧ aligned second l u.2 v.2 w.2 z.2 := by
  have hh (i : ℕ) (hi : i < l) : raw u i+raw v i = raw w i+raw z i := by
    simpa only [raw_spec _ hi,raw_spec _ (hi.trans_le hkl)] using he i hi
  exact ⟨fun i hi => (raw_split (hh i hi)).1,fun i hi => (raw_split (hh i hi)).2⟩

lemma sub_low {a d p q : ℕ} (hkl : l ≤ k) :
    Shear.aligned l (subword k a) (subword l d) (subword k p) (subword l q) ↔
      aligned second l a d p q := by
  unfold Shear.aligned aligned
  exact forall_congr' fun i => forall_congr' fun hi => by
    simp only [sub_spec _ hi,sub_spec _ (hi.trans_le hkl)]

lemma joint_inj (hk : start ≤ k)
    (hu : u ∈ primary.pool k ×ˢ aux.pool k) (hv : v ∈ primary.pool k ×ˢ aux.pool k)
    (he : ∀ i < k, Shear.x i (joint k u) = Shear.x i (joint k v)) : u = v := by
  have hh := low_split (k := k) (l := k) (u := u) (v := u) (w := v) (z := u)
    le_rfl (fun i hi => by rw [he i hi])
  exact Prod.ext
    (primary.inject first_tuned hk (mem_product.mp hu).1 (mem_product.mp hv).1
      (fun i hi => Nat.add_right_cancel (hh.1 i hi)))
    (aux.inject second_tuned hk (mem_product.mp hu).2 (mem_product.mp hv).2
      (fun i hi => Nat.add_right_cancel (hh.2 i hi)))

lemma cancel (L : Shear.Row i) (hi : i < k) (hh : u.1 = v.1)
    (he : Shear.Y L (joint k u) = Shear.Y L (joint k v)) :
    Shear.Y L (subword k u.2) = Shear.Y L (subword k v.2) := by
  have h₀ (j) (hj : j < k) :
      Shear.x j (joint k u) + Shear.x j (subword k v.2) =
      Shear.x j (joint k v) + Shear.x j (subword k u.2) := by
    rw [raw_spec _ hj,raw_spec _ hj,sub_spec _ hj,sub_spec _ hj,raw,raw,hh]
    omega
  have h₁ : Shear.Y L (joint k u) + Shear.Y L (subword k v.2) =
      Shear.Y L (joint k v) + Shear.Y L (subword k u.2) := by
    unfold Shear.Y
    rw [add_add_add_comm,add_add_add_comm (↑(Shear.x i (joint k v))) _ _
      (∑ j, L j * Shear.x j.val (subword k u.2)),← Nat.cast_add,← Nat.cast_add,
      h₀ i hi,← sum_add_distrib,← sum_add_distrib]
    apply congrArg (_ + ·)
    exact sum_congr rfl fun j _ => by
      rw [← mul_add,← mul_add,← Nat.cast_add,← Nat.cast_add,h₀ _ (j.isLt.trans hi)]
  rw [he] at h₁
  exact (add_left_cancel h₁).symm

end Erdos749.Split
