import Erdos749.CanyonAxis

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Canyon
open Trellis Reef
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q R M N : ℕ}

variable [NeZero P] [NeZero R]
  {X U : Finset (ZMod P)} {Y V : Finset (ZMod R)}

lemma sum_high {x y u v : ZMod (P*R)} (h : x+y = u+v) (ha : low P R x = low P R u)
    (hb : low P R y = low P R v) : high P R x + high P R y = high P R u + high P R v := by
  let L (w : ZMod (P*R)) := (low P R w).val
  let H (w : ZMod (P*R)) := (high P R w).val
  have he (z w : ZMod (P*R)) :
      (↑(L z + L w + P * (H z + H w)) : ZMod (P*R)) = z+w := by
    rw [show L z + L w + P * (H z + H w) = (L z + P*H z) + (L w + P*H w) by ring,
      Nat.cast_add]
    exact congrArg₂ (·+·) (encode_split z) (encode_split w)
  have hc := (ZMod.natCast_eq_natCast_iff ..).mp ((he x y).trans (h.trans (he u v).symm))
  rw [show L x = L u from congrArg ZMod.val ha,show L y = L v from congrArg ZMod.val hb] at hc
  have hu := Nat.ModEq.mul_left_cancel' (NeZero.ne P) (hc.add_left_cancel' _)
  simpa only [H,Nat.cast_add,ZMod.natCast_zmod_val] using
    (ZMod.natCast_eq_natCast_iff ..).mpr hu

lemma joins (h : Bound X U B) (g : Bound Y V K) (σ τ : ZMod P → ZMod R) :
    Bound (wheel X Y σ) (wheel U V τ) (B*K) := by
  intro z
  let L := Trellis.meet (wheel X Y σ) (wheel U V τ) z
  have fl (x : ZMod (P*R)) : low P R (z-x) = low P R z - low P R x := by
    simp only [bottom,map_sub]
  have ok (x) (hx : x ∈ L) :
      low P R x ∈ Trellis.meet X U (low P R z) ∧
      high P R x - σ (low P R x) ∈ Y ∧ high P R (z-x) - τ (low P R (z-x)) ∈ V := by
    obtain ⟨hx,hy⟩ := mem_meet.mp hx
    obtain ⟨hx,hx'⟩ := in_rows.mp (in_wheel.mp hx)
    obtain ⟨hy,hy'⟩ := in_rows.mp (in_wheel.mp hy)
    exact ⟨mem_meet.mpr ⟨hx,(fl x) ▸ hy⟩,hx',hy'⟩
  apply (count_rows (k:=K) L (low P R) _ (fun x hx => (ok x hx).1) ?_).trans
    (Nat.mul_le_mul_right _ (h (low P R z)))
  intro a _
  let M := Trellis.cell L (low P R) a
  by_cases hn : M.Nonempty
  · obtain ⟨u,hu⟩ := hn
    obtain ⟨_,hu⟩ := mem_cell.mp hu
    apply le_trans _ (g (high P R u + high P R (z-u) - σ a - τ (low P R z - a)))
    apply card_le_card_of_injOn (fun x => high P R x - σ a)
    · intro x hx
      obtain ⟨hx,hx'⟩ := mem_cell.mp hx
      obtain ⟨-,hy,hy'⟩ := ok x hx
      rw [fl,hx'] at hy'
      rw [hx'] at hy
      have hh := sum_high (show x+(z-x) = u+(z-u) by abel) (hx'.trans hu.symm)
        (by rw [fl,fl,hx',hu])
      apply mem_meet.mpr
      refine ⟨hy,?_⟩
      rw [← hh]
      have drop (a b c d : ZMod R) : a+b-c-d-(a-c) = b-d := by abel
      rwa [drop]
    intro x hx y hy he
    have hh := (mem_cell.mp hx).2.trans (mem_cell.mp hy).2.symm
    rw [← encode_split x,← encode_split y,hh,sub_left_inj.mp he]
  · change M.card ≤ K
    rw [not_nonempty_iff_eq_empty.mp hn]
    simp

end Erdos749.Canyon
