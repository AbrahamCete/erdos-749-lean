import Erdos749.BasinSettle

/-! No exceptional density windows. The previous complete prefix
and the current illuminated interval are charged separately. -/

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise BigOperators
noncomputable section
namespace Erdos749.Basin
open Erdos749.Inlet
open Erdos749.Sound
variable {e K P m k n t r s x y z u v w i j l c d : ℕ}
    {X Y : Finset ℕ}
variable {R C J : ℕ}

open Erdos749.Reed

variable {S : ℕ → ℕ} {Z : ℕ → Finset ℕ} {A : Set ℕ}

variable (h : Route S Z c)


lemma lit_part (h : lit A s e) (hl : 2^s ≤ t) (hu : t < endAt s e) :
    #(misses A (2^s) t)*amp e ≤ 65536*t := by
  have hp := (Nat.two_pow_pos _).trans_le hl
  have hs := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) hl
  have hh : Nat.log 2 t < s+Inlet.span e := Nat.log_lt_of_lt_pow hp.ne' hu
  let i := Nat.log 2 t+1-s
  have hi : s+i=Nat.log 2 t+1 := by unfold i; omega
  have ht := h i (by omega)
  rw [hi,pow_succ] at ht
  have hw : misses A (2^s) t ⊆ misses A (2^s) (2^Nat.log 2 t*2) := by
    intro x hx
    obtain ⟨hl,hu,hn⟩ := missed.mp hx
    rw [← pow_succ]
    exact missed.mpr ⟨hl,hu.trans (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) _),hn⟩
  have := Nat.pow_log_le_self 2 hp.ne'
  exact ((Nat.mul_le_mul_right _ (card_le_card hw)).trans ht).trans (by omega)

lemma lit_stop (h : lit A s e) (hw : Window e s) :
    #(misses A 0 (endAt s e))*amp e ≤ 65537*endAt s e := by
  have hh : amp e < Inlet.span e := by
    obtain ⟨_,_⟩ := hw.comfort
    unfold Inlet.span
    omega
  let i := Inlet.span e - 1
  apply h.warm (show i < Inlet.span e by omega) (by omega)
  · exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.pow_le_pow_right (by decide) (by omega)

include h
lemma Route.bright (hi : 0 < i) (hl : 2^(S i) ≤ t) (hu : t < 2^(S (i+1))) :
    #(misses (stream Z) 0 t)*amp (epoch (S i)) ≤ 196611*t := by
  have hh : misses (stream Z) 0 t ⊆
      misses (stream Z) 0 (2^(S i)) ∪ misses (stream Z) (2^(S i)) t := by
    intro x hx
    obtain ⟨_,hx,hn⟩ := missed.mp hx
    rw [mem_union,missed,missed]
    exact (lt_or_ge x (2^(S i))).imp (fun h => ⟨Nat.zero_le _,h,hn⟩) (fun h => ⟨h,hx,hn⟩)
  apply le_trans (Nat.mul_le_mul_right _ ((card_le_card hh).trans (card_union_le ..)))
  rw [add_mul]
  rw [h.next] at hu
  have hp := lit_part (h.coverAt _) hl hu
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hg := lit_stop (h.coverAt j) (h.live _)
  have he : endAt (S j) (epoch (S j)) = 2^(S (j+1)) := by rw [h.next]; rfl
  rw [he] at hg
  have hq := Nat.mul_le_mul_left (#(misses (stream Z) 0 (2^(S (j+1))))) (h.ratio j)
  rw [← mul_assoc,mul_comm _ 2,mul_assoc] at hq
  calc
    _ ≤ 2*(65537*t) + 65536*t :=
      Nat.add_le_add (hq.trans (Nat.mul_le_mul_left 2
        (hg.trans (Nat.mul_le_mul_left 65537 hl)))) hp
    _ ≤ _ := by omega

lemma Route.cover_index (hi : 0 < i) (ht : 2^(S i) ≤ t) :
    ∃ j ≥ i, 2^(S j) ≤ t ∧ t < 2^(S (j+1)) := by
  have hh := Nat.le_log_of_pow_le (by decide : 1 < (2:ℕ)) ht
  obtain ⟨j,hj,hj'⟩ := h.segment ((h.ordered.monotone hi.le).trans hh)
  have he : i < j+1 := h.ordered.lt_iff_lt.mp (hh.trans_lt hj')
  have hp := (Nat.two_pow_pos _).trans_le ht
  exact ⟨j,by omega,(Nat.pow_le_pow_right (by decide) hj).trans (Nat.pow_log_le_self _ hp.ne'),
    (Nat.lt_pow_succ_log_self (by decide : 1 < (2:ℕ)) _).trans_le
      (Nat.pow_le_pow_right (by decide) hj')⟩

set_option exponentiation.threshold 2048 in
lemma Route.deficit : ∀ᶠ t in atTop,
    Nat.log 2 t * #(misses (stream Z) 0 t)^1002 ≤ (2^20*t)^1002 := by
  filter_upwards [eventually_ge_atTop (2^(S 1))] with t ht
  obtain ⟨j,hj,hl,hu⟩ := h.cover_index (by decide : 0 < 1) ht
  have hp := (Nat.two_pow_pos _).trans_le hl
  have hh : Nat.log 2 t ≤ 2*S j := by
    refine (Nat.log_lt_of_lt_pow hp.ne' hu).le.trans ?_
    rw [h.next]
    exact (earlier _).trans (short (h.live _))
  refine (Nat.mul_le_mul_right _ ((h.live _).ceil hh)).trans ?_
  rw [← mul_pow]
  apply Nat.pow_le_pow_left
  rw [mul_assoc,mul_comm (amp _)]
  have := h.bright hj hl hu
  omega

lemma Route.complete : (stream Z + stream Z).lowerDensity = 1 := by
  apply le_antisymm
  · apply liminf_le_of_le (isBoundedUnder_of_eventually_ge
      (Eventually.of_forall (partial_nonneg _)))
    intro b hb
    obtain ⟨n,hn⟩ := hb.exists
    exact hn.trans (partial_le_one _ n)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (65537/ε)
  rw [← sub_le_iff_le_add]
  apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop (partial_le_one _))
  let i := threshold (3*k)
  have hi : 0 < i := threshold_pos _
  filter_upwards [eventually_ge_atTop (2^(S i))] with t ht
  obtain ⟨j,hj,hl,hu⟩ := h.cover_index hi ht
  have h₁ : 3*k ≤ amp (epoch (S j)) :=
    (threshold_le (hj.trans (h.ordered.id_le j))).trans Nat.lt_two_pow_self.le
  refine density_high hε hk ((Nat.two_pow_pos _).trans_le ht) ?_
  have h₂ := (Nat.mul_le_mul_left _ h₁).trans (h.bright (hi.trans_le hj) hl hu)
  rw [← mul_assoc,mul_comm _ 3,mul_assoc] at h₂
  omega

end Erdos749.Basin
