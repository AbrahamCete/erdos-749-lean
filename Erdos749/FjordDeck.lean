import Erdos749.FjordTilt

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-! Two markets for the low tile. A near history costs a logarithmic
quotient; a remote history costs a constant (at a fixed size envelope). -/

variable {H : ℕ} {P Y : Finset (Word a)} {β B : ℝ}

lemma deck_of (hc : Covers P P) (hs : Bound P P C) : Deck C P := by
  refine ⟨?_,hs,hc⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [mul_pow,← pow_mul,mul_comm a, pow_mul]
  exact (Trident.size hc hs).2.trans (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) C))

def reserve (H : ℕ) := (128*H)^5000

set_option exponentiation.threshold 5000 in
lemma reserve_big (H : ℕ) : 64*H ≤ reserve H := by
  unfold reserve
  exact le_trans (by omega : 64*H ≤ 128*H) (Nat.le_self_pow (by decide) _)

lemma reserve_pos (hH : 1 ≤ H) : 1 ≤ reserve H :=
  le_trans (by omega : 1 ≤ 64*H) (reserve_big H)

set_option exponentiation.threshold 5000 in
lemma overfull (h : ¬ 64*H ≤ 2^(a/5000)) : 2^a ≤ reserve H := by
  unfold reserve
  have he : 2^(a/5000+1) ≤ 128*H := by rw [pow_succ]; omega
  calc
    _ ≤ 2^((a/5000+1)*5000) := Nat.pow_le_pow_right (by decide) (by omega)
    _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left he _

lemma band_power (a : ℕ) : 2^band a ≤ a+1 := by
  by_cases ha : a = 0
  · simp [ha,band]
  exact (band_lower ha).trans (by omega)

lemma near_demand (hH : 1 ≤ H) (hy : Y.card ≤ 64*H*2^a) :
    2^band a * demand a Y ≤ (reserve H:ℝ)*(a+1) := by
  have h₁ : 1 ≤ (reserve H:ℝ) := by exact_mod_cast reserve_pos hH
  have h₂ : demand a Y ≤ (reserve H:ℝ) := by
    refine max_le (le_trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))) (by simpa only [div_one] using h₁)) ?_
    rw [div_le_iff₀ (by positivity)]
    exact_mod_cast hy.trans (Nat.mul_le_mul_right _ (reserve_big H))
  rw [mul_comm (reserve H:ℝ)]
  exact mul_le_mul (by exact_mod_cast band_power a) h₂ (by unfold demand; positivity)
    (by positivity)

lemma far_demand (hH : 1 ≤ H) (hy : Y.card ≤ 64*H*2^(a/2)) :
    2^(a/5000) * demand a Y ≤ (reserve H:ℝ)*(a+1) := by
  refine le_trans ?_ (le_mul_of_one_le_right (Nat.cast_nonneg (reserve H))
    (by simp : (1:ℝ) ≤ a+1))
  unfold demand
  rw [mul_max_of_nonneg _ _ (by positivity),mul_div_cancel₀ _ (by positivity),← mul_div_assoc]
  refine max_le (by exact_mod_cast reserve_pos hH) ?_
  rw [div_le_iff₀ (by positivity)]
  have he : 2^(a/5000)*Y.card ≤ reserve H*2^a := by
    apply (Nat.mul_le_mul_left _ hy).trans
    rw [mul_comm, mul_assoc,← pow_add]
    exact Nat.mul_le_mul (reserve_big H) (Nat.pow_le_pow_right (by decide) (by omega))
  exact_mod_cast he

lemma low_gate (hb : β ≤ C) (hB : B ≤ C) (hH : 1 ≤ H)
    (hy : 2^j * demand a Y ≤ (reserve H:ℝ)*(a+1)) :
    Gate (pot a) β (B*demand a Y) (↑(400000*(C*reserve H)*toll a j : ℕ)) := by
  apply gate
  · exact hb.trans (by exact_mod_cast Nat.le_mul_of_pos_right C (reserve_pos hH))
  rw [mul_left_comm,Nat.cast_mul,mul_assoc]
  exact mul_le_mul hB hy (by unfold demand; positivity) (Nat.cast_nonneg _)

lemma market (h : Trident.Complete C β B) (hβ : β ≤ D) (hB : B ≤ D)
    (ha : 100000000 ≤ a) (hH : 1 ≤ H) (hs : 64*H ≤ 2^(a/5000))
    (Y Z : Finset (Word a)) (hy : Y.card ≤ 64*H*2^a) (hz : Z.card ≤ 64*H*2^(a/2)) :
    ∃ P : Finset (Word a), Deck C P ∧
      Bound P Y (400000*(D*reserve H)*toll a (band a)) ∧
      Bound P Z (400000*(D*reserve H)*5001) := by
  have hsize : Sized a {Y,Z} ∅ := by
    refine ⟨card_le_two.trans ?_,by simp,?_,by simp⟩
    · exact Nat.le_self_pow (by omega) _
    intro s h'
    have h' : s.card ≤ 64*H*2^a := by
      rcases mem_insert.mp h' with rfl|hs'
      · exact hy
      rw [mem_singleton.mp hs']
      exact hz.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
    exact h'.trans (by rw [pow_add,mul_comm]; exact Nat.mul_le_mul_left _ hs)
  obtain ⟨Ω,i,j,f,hf,hc,hl⟩ := h.supply a ha _ hsize
  let L : Finset (Bool × Word a) := univ
  let M (u : Bool) := if u then Y else Z
  let A (u : Bool) := if u then band a else a/5000
  let r (z : Bool × Word a) := (↑(400000*(D*reserve H)*toll a (A z.1) : ℕ) : ℝ)
  have hcL : L.card ≤ (pot a)^20001 := by
    simp only [L,card_univ,Fintype.card_prod,Fintype.card_bool,word_card]
    refine le_trans ?_ (pot_card a)
    have h₁ := Nat.le_mul_of_pos_left (4^a) (Nat.succ_pos a)
    have h₂ := Nat.le_mul_of_pos_right 72 (by positivity : 0 < 4^a)
    rw [mul_comm 2]
    exact Nat.mul_le_mul h₁ (by omega)
  have hg (z : Bool × Word a) (_ : z ∈ L) :
      Gate (pot a) β (B*demand a (M z.1)) (r z) := by
    apply low_gate hβ hB hH
    cases z with
    | mk u t =>
      cases u
      · exact far_demand hH hz
      · exact near_demand hH hy
  obtain ⟨w,hw⟩ := together (pot_large a) h.bpos L hcL
    (fun z w => (mixed (M z.1) (f w) z.2 : ℝ)) _ r
    (fun z _ => hl _ (by unfold M; split <;> simp) _) hg
  refine ⟨f w,deck_of (hf w w) (hc w w),fun z => ?_,fun z => ?_⟩
  · rw [mixed_symm]
    exact Nat.cast_le.mp (hw (true,z) (mem_univ _))
  · rw [mixed_symm]
    exact le_trans (Nat.cast_le.mp (hw (false,z) (mem_univ _)))
      (Nat.mul_le_mul_left _ (toll_end a))

lemma Deck.raise (h : Deck C P) (hd : C ≤ D) : Deck D P :=
  ⟨h.size.trans (Nat.mul_le_mul_right _ hd),fun z => (h.self z).trans hd,h.cover⟩

lemma trivial_bound (hp : P.card ≤ K) (Y : Finset (Word a)) :
    Bound P Y K := by
  intro t
  exact (card_le_card (fun _ hx => (mem_meet.mp hx).1)).trans hp

lemma basic (h : Trident.Complete C β B) (ha : 100000000 ≤ a) :
    ∃ P : Finset (Word a), Deck C P := by
  obtain ⟨Ω,i,j,f,hf,hc,_⟩ := h.supply a ha ∅ (by constructor <;> simp)
  obtain ⟨w⟩ := j
  exact ⟨f w,deck_of (hf w w) (hc w w)⟩

lemma tiny (ha : 4^a ≤ C) : Deck C (univ : Finset (Word a)) := by
  have he : (univ : Finset (Word a)).card ≤ C := by simpa [word_card] using ha
  exact ⟨he.trans (Nat.le_mul_of_pos_right _ (by positivity)),
    fun z => (card_le_card (fun _ hx => (mem_meet.mp hx).1)).trans he,fun z =>
      ⟨0,mem_univ _,z,mem_univ _,zero_add _⟩⟩

structure Fleet (C : ℕ) : Prop where
  pos : 1 ≤ C
  provide : ∀ {a H : ℕ}, 1 ≤ H → ∀ Y Z : Finset (Word a),
    Y.card ≤ 64*H*2^a → Z.card ≤ 64*H*2^(a/2) →
    ∃ P : Finset (Word a), Deck C P ∧
      Bound P Y (C*reserve H*toll a (band a)) ∧ Bound P Z (C*reserve H)

lemma furnish (h : Trident.Complete C β B) (hβ : β ≤ D) (hB : B ≤ D)
    (hc : C ≤ K) (hL : 100000000 ≤ L) (hs : 4^L ≤ K) (hk : 400000*D*5001 ≤ K) :
    Fleet K := by
  refine ⟨h.cpos.trans_le hc,?_⟩
  intro a H hH Y Z hy hz
  have aux (P : Finset (Word a)) (hs : P.card ≤ K*reserve H) :
      Bound P Y (K*reserve H*toll a (band a)) ∧ Bound P Z (K*reserve H) :=
    ⟨trivial_bound (hs.trans (Nat.le_mul_of_pos_right _ (toll_pos ..))) _,trivial_bound hs _⟩
  by_cases ha : L ≤ a
  · have ha' := hL.trans ha
    by_cases hf : 64*H ≤ 2^(a/5000)
    · obtain ⟨P,hP,hY,hZ⟩ := market h hβ hB ha' hH hf Y Z hy hz
      have hk' : 400000*(D*reserve H)*5001 ≤ K*reserve H :=
        (le_of_eq (by ring)).trans (Nat.mul_le_mul_right _ hk)
      refine ⟨P,hP.raise hc,fun z => (hY z).trans (Nat.mul_le_mul_right _ ?_),
        fun z => (hZ z).trans hk'⟩
      exact (Nat.le_mul_of_pos_right _ (by decide : 0 < 5001)).trans hk'
    obtain ⟨P,hP⟩ := basic h ha'
    exact ⟨P,hP.raise hc,aux P (hP.size.trans (Nat.mul_le_mul hc (overfull hf)))⟩
  · have hh := (Nat.pow_le_pow_right (by decide : 0 < 4) (not_le.mp ha).le).trans hs
    have hu : (univ : Finset (Word a)).card ≤ K := by simpa [word_card] using hh
    exact ⟨_,tiny hh,aux _ (hu.trans (Nat.le_mul_of_pos_right _ (reserve_pos hH)))⟩

lemma fleet_aux (L : ℕ) (hL : 100000000 ≤ L) : ∃ C, Fleet C := by
  obtain ⟨C,β,B,h⟩ := Trident.supply
  obtain ⟨D,hD⟩ := exists_nat_gt (max β B)
  refine ⟨C + 4^L + 400000*D*5001, furnish h
    ((le_max_left ..).trans hD.le) ((le_max_right ..).trans hD.le) ?_ hL ?_ ?_⟩
  · exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  · exact (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  · exact Nat.le_add_left ..

theorem fleet : ∃ C, Fleet C := fleet_aux _ le_rfl

end Erdos749.Fjord
