import Erdos749.GrovePitch

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Bounds at all earlier scales are replayed simultaneously. The
cardinality penalty from the three leading blocks vanishes with U. -/

variable {A : Set ℕ} {S : Calendar} {I : Set ℕ}

lemma Stamp.count (h : Stamp A k a u) :
    (k-1)*(u*4^a) ≤ k*(box (A+A) ((u+3)*4^a)).card := by
  have he : strip a u ⊆ box (A+A) ((u+3)*4^a) ∪ missing A a u := by
    intro t ht
    by_cases hh : t ∈ A+A
    · exact mem_union_left _ (mem_box.mpr ⟨(mem_Ico.mp ht).2,hh⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨ht,hh⟩)
  have hc := Nat.mul_le_mul_left k ((card_le_card he).trans (card_union_le ..))
  rw [strip_card,mul_add] at hc
  rw [Nat.sub_mul,one_mul]
  have := h u le_rfl
  omega

lemma density (hk : 0 < k)
    (hc : K*(u*4^a) ≤ k*(box (A+A) ((u+3)*4^a)).card) :
    (K:ℝ)*u / ((k:ℝ)*(u+3)) ≤ (A+A).partialDensity Set.univ ((u+3)*4^a) := by
  rw [partial_eq,preCount]
  push_cast
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have he : (K:ℝ)*(u*4^a) ≤ (k:ℝ)*(box (A+A) ((u+3)*4^a)).card := by exact_mod_cast hc
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (u:ℝ)+3)]

lemma upper_from (hk : 0 < k)
    (h : ∃ᶠ a : ℕ in atTop, K*(u*4^a) ≤ k*(box (A+A) ((u+3)*4^a)).card) :
    (K:ℝ)*u / ((k:ℝ)*(u+3)) ≤ (A+A).upperDensity := by
  refine le_limsup_of_frequently_le ?_
    (isBoundedUnder_of_eventually_le (Eventually.of_forall (partial_le_one _)))
  rw [frequently_atTop]
  intro y
  obtain ⟨a,ha,hc⟩ := frequently_atTop.mp h y
  have hp : a < 4^a := Nat.lt_pow_self (by decide)
  exact ⟨_,ha.trans (hp.le.trans (Nat.le_mul_of_pos_left _ (by omega))),density hk hc⟩

lemma one_upper (h : ∃ᶠ a : ℕ in atTop, Run A a u) :
    (u:ℝ)/(u+3) ≤ (A+A).upperDensity := by
  simpa only [Nat.cast_one,one_mul] using upper_from (A:=A) (u:=u)
    (K:=1) (k:=1) (by decide) (h.mono (fun _ hr => Nat.mul_le_mul_left _ hr.count))

lemma exact_of (h : Copies A S I) (ha : a ∈ I) (hk : u < k)
    (hh : k*(holes (S a) u).card ≤ u) : Run A a u := by
  apply h.run ha
  intro v hv
  by_contra hn
  have hp : 1 ≤ (holes (S a) u).card :=
    card_pos.mpr ⟨v,mem_sdiff.mpr ⟨mem_range.mpr hv,hn⟩⟩
  exact (not_le_of_gt hk) ((Nat.le_mul_of_pos_right _ hp).trans hh)

theorem recall :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {u k K r : ℕ}, 0 < k → 1 ≤ r → FiniteTest.test k K (2*u) →
      ∃ A : Set ℕ, (∀ t, sumRep A t ≤ B*(K+2^r)) ∧
        (∀ a ∈ hosts r u, Stamp A k a u ∧ (u < k → Run A a u)) ∧
        (↑(k-1 : ℕ) : ℝ)*u / ((k:ℝ)*(u+3)) ≤ (A+A).upperDensity ∧
        (u < k → (u:ℝ)/(u+3) ≤ (A+A).upperDensity) := by
  obtain ⟨C,hC,ht⟩ := transfer
  refine ⟨C*10001,by omega,?_⟩
  intro u k K r hk hr hh
  obtain ⟨F,hF,hg,he⟩ := crop hh
  obtain ⟨A,hc,hp⟩ := of_templates (U:=fun _ => u) (f:=fun _ => r)
    (S:=fun _ => F) (V:=fun _ => K) monotone_const C ht (fun _ _ => hF) (fun _ _ => hg)
  have hs (a : ℕ) (ha : a ∈ hosts r u) : Stamp A k a u ∧ (u < k → Run A a u) :=
    ⟨hc.stamp ha he,fun hl => exact_of hc ha hl (he u le_rfl)⟩
  have hf := hosts_freq hr u
  refine ⟨A,?_,hs,upper_from hk (hf.mono (fun _ ha => (hs _ ha).1.count)),
    fun hu => one_upper (hf.mono (fun _ ha => (hs _ ha).2 hu))⟩
  intro t
  rcases Nat.eq_zero_or_pos (sumRep A t) with hz|hz
  · rw [hz]; exact Nat.zero_le _
  obtain ⟨a,_,_,hp'⟩ := hp _ hz
  rw [mul_assoc]
  apply hp'.trans
  exact Nat.mul_le_mul_left _ (by simp only [Larch.fee]; omega)

end Erdos749.Grove
