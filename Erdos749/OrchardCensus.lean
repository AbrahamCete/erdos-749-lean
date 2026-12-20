import Erdos749.OrchardBranch

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}

/-- All early odd multiples occur as internal nodes. The only omissions
from a full initial interval are powers of two. -/
lemma Stage.due (S : Stage c) {i : ℕ} (hi : i + 4 ≤ 2 * S.u) :
    c.M * (S.w * i) ≤ 2 * (c.M - 1) * S.f := by
  unfold f
  have he : c.M * i ≤ 2 * (c.M - 1) * S.u := by
    have hh := Nat.mul_le_mul_right S.u (Nat.sub_add_cancel c.mp).ge
    have ht := Nat.mul_le_mul_right S.u (Nat.sub_add_cancel c.mp).le
    nlinarith [Nat.mul_le_mul_left c.M hi, S.hi]
  calc
    _ = S.w * (c.M * i) := by ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_left S.w he).trans (le_of_eq (by ac_rfl))

lemma Stage.branch_at (S : Stage c) {i : ℕ} (hi : i + 4 ≤ 2 * S.u)
    (hi' : 0 < i) (hd : ¬ Dyad i) :
    S.w * i ∈ S.branches.image stamp := by
  obtain ⟨k, _, ⟨v, rfl⟩, he⟩ := Nat.exists_eq_two_pow_mul_odd hi'.ne'
  cases v with
  | zero => exact (hd ⟨k, by simpa using he⟩).elim
  | succ v =>
    let b := S.w * 2 ^ k
    let l := Leaf.mk (b * v) b
    have h : Binary l := ⟨S.dyW.mul ⟨_, rfl⟩, dvd_mul_right _ _⟩
    have hs : stamp l = S.w * i := by
      unfold stamp Leaf.stop
      simp only [l, b]
      rw [he]; ring
    have hp : Paid S l := by rw [Paid, hs]; exact S.due hi
    have hh : l.stop ≤ S.f := by have := hp.early; omega
    exact mem_image.mpr ⟨l, in_branches.mpr ⟨⟨h, hh, .inr hp⟩,
      Nat.le_mul_of_pos_right _ (by positivity)⟩, hs⟩

theorem Stage.branches_many (S : Stage c) :
    2 * S.u ≤ S.branches.card + (c.m + 6) := by
  let V := (Icc 1 (2 * S.u - 4)).image (S.w * ·)
  let W := (range (c.m + 2)).image fun k => S.w * 2 ^ k
  have hv : V.card = 2 * S.u - 4 := by
    unfold V
    rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left S.wp h),
      Nat.card_Icc]
    omega
  have hw : W.card ≤ c.m + 2 := card_image_le.trans (card_range _).le
  have hh : V ⊆ S.branches.image stamp ∪ W := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hi', hi⟩ := mem_Icc.mp hi
    by_cases h : Dyad i
    · obtain ⟨k, rfl⟩ := h
      have hk : 2 ^ k < 2 ^ (c.m + 2) := by
        rw [pow_add]
        have := S.hi
        change 2 ^ k < c.M * 4
        omega
      exact mem_union_right _ (mem_image.mpr ⟨k,
        mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hk), rfl⟩)
    exact mem_union_left _ (S.branch_at (by omega) hi' h)
  have he := (card_le_card hh).trans ((card_union_le _ _).trans (Nat.add_le_add
    card_image_le hw))
  omega

theorem Stage.front_small (S : Stage c) : S.front.card ≤ c.m + 6 := by
  have := front_count S; have := S.branches_many; omega

theorem Stage.leaves_small (S : Stage c) : S.leaves.card ≤ c.m + 7 := by
  rw [leaves, card_insert_of_notMem S.tip_fresh]
  exact Nat.succ_le_succ S.front_small

theorem Stage.self_price (S : Stage c) : 2 ^ S.leaves.card ≤ 128 * c.M := by
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) S.leaves_small).trans
    (le_of_eq (by rw [pow_add, mul_comm]; rfl))

end Erdos749.Orchard
