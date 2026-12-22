import Erdos749.FjordSparse

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Larch
open Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! A single mixed test against the *entire* earlier occupied history.
An unused gap of j base-four positions permits a tilt proportional to j. -/

variable {β B : ℝ} {Y : Finset (Word a)}

lemma gap_demand (hH : 1 ≤ H) (hy : Y.card ≤ 64*H*2^b)
    (hj : j ≤ a/5000) (hb : b+j ≤ a) :
    2^j * demand a Y ≤ (reserve H:ℝ)*(a+1) := by
  refine le_trans ?_ (le_mul_of_one_le_right (Nat.cast_nonneg (reserve H))
    (by simp : (1:ℝ) ≤ a+1))
  unfold demand
  rw [mul_max_of_nonneg _ _ (by positivity),← mul_div_assoc,← mul_div_assoc]
  have h₁ : 2^j ≤ reserve H*2^(a/5000) :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) hj).trans
      (Nat.le_mul_of_pos_left _ (reserve_pos hH))
  have h₂ : 2^j * Y.card ≤ reserve H*2^a := by
    apply (Nat.mul_le_mul_left _ hy).trans
    rw [mul_comm,mul_assoc,← pow_add]
    exact Nat.mul_le_mul (reserve_big H) (Nat.pow_le_pow_right (by decide) hb)
  refine max_le ((div_le_iff₀ (by positivity)).mpr ?_) ((div_le_iff₀ (by positivity)).mpr ?_)
  · rw [mul_one]; exact_mod_cast h₁
  exact_mod_cast h₂

lemma order (h : Trident.Complete C β B) (hβ : β ≤ D) (hB : B ≤ D)
    (ha : 100000000 ≤ a) (hH : 1 ≤ H) (hs : 64*H ≤ 2^(a/5000))
    (hy : Y.card ≤ 64*H*2^b) (hj : j ≤ a/5000) (hb : b+j ≤ a) :
    ∃ P : Finset (Word a), Deck C P ∧
      Bound P Y (400000*(D*reserve H)*toll a j) := by
  have hsize : Sized a {Y} ∅ := by
    refine ⟨by simp; exact one_le_pow₀ (by decide),by simp,?_,by simp⟩
    intro s h'
    rw [mem_singleton.mp h',pow_add,mul_comm (2^a)]
    exact hy.trans (Nat.mul_le_mul hs (Nat.pow_le_pow_right (by decide) (by omega)))
  obtain ⟨Ω,i,j',f,hf,hc,hl⟩ := h.supply a ha _ hsize
  have hu : (univ : Finset (Word a)).card ≤ (pot a)^20001 := by
    rw [card_univ,word_card]
    refine le_trans ?_ (pot_card a)
    exact (Nat.le_mul_of_pos_left _ (Nat.succ_pos a)).trans
      (Nat.le_mul_of_pos_right _ (by positivity))
  obtain ⟨w,hw⟩ := together (pot_large a) h.bpos univ hu
    (fun z w => (mixed Y (f w) z : ℝ)) (fun _ => B*demand a Y)
    (fun _ => (↑(400000*(D*reserve H)*toll a j : ℕ)))
    (fun z _ => hl _ (mem_singleton_self _) z)
    (fun _ _ => low_gate hβ hB hH (gap_demand hH hy hj hb))
  exact ⟨f w,deck_of (hf w w) (hc w w),fun z => by
    rw [mixed_symm]
    exact Nat.cast_le.mp (hw z (mem_univ _))⟩

structure Supply (C : ℕ) : Prop where
  pos : 1 ≤ C
  provide : ∀ {a H b j : ℕ}, 1 ≤ H → ∀ Y : Finset (Word a),
    Y.card ≤ 64*H*2^b → j ≤ a/5000 → b+j ≤ a →
      ∃ P : Finset (Word a), Deck C P ∧ Bound P Y (C*reserve H*toll a j)

lemma supply_of (h : Trident.Complete C β B) (hβ : β ≤ D) (hB : B ≤ D)
    (hc : C ≤ K) (hL : 100000000 ≤ L) (hs : 4^L ≤ K) (hk : 400000*D ≤ K) :
    Supply K := by
  refine ⟨h.cpos.trans_le hc,?_⟩
  intro a H b j hH Y hy hj hb
  have aux (P : Finset (Word a)) (hp : P.card ≤ K*reserve H) :
      Bound P Y (K*reserve H*toll a j) :=
    trivial_bound (hp.trans (Nat.le_mul_of_pos_right _ (toll_pos ..))) _
  by_cases ha : L ≤ a
  · have ha' := hL.trans ha
    by_cases hf : 64*H ≤ 2^(a/5000)
    · obtain ⟨P,hP,hY⟩ := order h hβ hB ha' hH hf hy hj hb
      refine ⟨P,hP.raise hc,fun z => (hY z).trans (Nat.mul_le_mul_right _ ?_)⟩
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ hk
    obtain ⟨P,hP⟩ := basic h ha'
    exact ⟨P,hP.raise hc,aux P (hP.size.trans (Nat.mul_le_mul hc (overfull hf)))⟩
  have hh := (Nat.pow_le_pow_right (by decide : 0 < 4) (not_le.mp ha).le).trans hs
  have hu : (univ : Finset (Word a)).card ≤ K := by simpa [word_card] using hh
  exact ⟨_,tiny hh,aux _ (hu.trans (Nat.le_mul_of_pos_right _ (reserve_pos hH)))⟩

lemma supply_aux (L : ℕ) (hL : 100000000 ≤ L) : ∃ C, Supply C := by
  obtain ⟨C,β,B,h⟩ := Trident.supply
  obtain ⟨D,hD⟩ := exists_nat_gt (max β B)
  refine ⟨C + 4^L + 400000*D, supply_of h
    ((le_max_left ..).trans hD.le) ((le_max_right ..).trans hD.le) ?_ hL ?_ ?_⟩
  · exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  · exact (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  · exact Nat.le_add_left ..

theorem supply : ∃ C, Supply C := supply_aux _ le_rfl

end Erdos749.Larch
