import Erdos749.GroveBand

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Each scale may request its own finite pattern. Width is charged in
the geometry; only its representation cap will enter the price. -/

variable {S : Calendar} {w j : ℕ → ℕ} {I : Set ℕ}
    {Q : ∀ a, CardAt C a}

structure Layout (I : Set ℕ) (S : Calendar) (w j : ℕ → ℕ) : Prop where
  gap : ∀ a ∈ I, j a ≤ a/5000
  next : ∀ a ∈ I, ∀ b ∈ I, b < a → b+w b + 1+j a ≤ a
  size : ∀ a ∈ I, 2*(S a).card ≤ 2^w a
  span : ∀ a ∈ I, ∀ x ∈ S a, x+3 ≤ 4^w a

def rack (Q : ∀ a, CardAt C a) (S : Calendar) (a : ℕ) := slab (Q a).val (S a)

def prior (I : Set ℕ) (a : ℕ) := (range a).filter (· ∈ I)

def archive (Q : ∀ a, CardAt C a) (S : Calendar) (I : Set ℕ) (a : ℕ) :=
  (prior I a).biUnion (rack Q S)

@[simp] lemma mem_prior : i ∈ prior I a ↔ i < a ∧ i ∈ I := by simp [prior]

lemma Layout.past (h : Layout I S w j) (ha : a ∈ I) (hy : y ∈ archive Q S I a) :
    y < 4^a := by
  obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
  obtain ⟨hi,hi'⟩ := mem_prior.mp hi
  have he := h.next _ ha i hi' hi
  exact (extent (h.span i hi') hy).2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

lemma Layout.volume (h : Layout I S w j) (ha : a ∈ I) (Q : ∀ a, CardAt C a) :
    (archive Q S I a).card ≤ 64*C*2^(a-j a) := by
  let f (i : ℕ) := i+w i
  have hi : Set.InjOn f ↑(prior I a) := by
    intro i hi k hk he
    have hu := (mem_prior.mp hi).2
    have hv := (mem_prior.mp hk).2
    dsimp [f] at he
    rcases lt_trichotomy i k with hl|hl|hl
    · have := h.next k hv i hu hl; omega
    · assumption
    have := h.next i hu k hv hl; omega
  have hb (v : ℕ) (hv : v ∈ (prior I a).image f) : v < a-j a := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    obtain ⟨hl,hi⟩ := mem_prior.mp hi
    have := h.next a ha i hi hl
    unfold f
    omega
  have hs : (∑ i ∈ prior I a, 2^f i) ≤ 2^(a-j a) := by
    have hh := Nat.geomSum_lt (by decide : 2 ≤ 2) hb
    rw [sum_image hi] at hh
    exact hh.le
  calc
    _ ≤ ∑ i ∈ prior I a, (rack Q S i).card := card_biUnion_le ..
    _ ≤ ∑ i ∈ prior I a, C*2^f i :=
      sum_le_sum (fun i hi => slab_card (Q i).property (h.size _ (mem_prior.mp hi).2))
    _ ≤ _ := by
      rw [← mul_sum]
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (by decide)) hs

theorem selectors (h : Layout I S w j) (hs : Supply C) :
    ∃ Q : ∀ a, CardAt C a, ∀ a ∈ I,
      Bound (Q a).val (residues a (archive Q S I a)) (C*reserve C*toll a (j a)) := by
  obtain ⟨Y⟩ := defaults hs
  have hsel (a : ℕ) (U : ∀ a, CardAt C a) : ∃ P : CardAt C a, a ∈ I →
      Bound P.val (residues a (archive U S I a)) (C*reserve C*toll a (j a)) := by
    by_cases ha : a ∈ I
    · have hj := h.gap a ha
      obtain ⟨P,hP,h'⟩ := hs.provide hs.pos (residues a (archive U S I a))
        (card_image_le.trans (h.volume ha U)) hj (Nat.sub_add_cancel
          (hj.trans (Nat.div_le_self ..))).le
      exact ⟨⟨P,hP⟩,fun _ => h'⟩
    exact ⟨Y a,fun hu => (ha hu).elim⟩
  choose f hf using hsel
  obtain ⟨Q,hQ⟩ := weave Y f
  refine ⟨Q,fun a ha => ?_⟩
  obtain ⟨U,he,hu⟩ := hQ a
  have hv : archive Q S I a = archive U S I a := by
    apply biUnion_congr rfl
    intro i hi
    rw [rack,rack,he i (mem_prior.mp hi).1]
  rw [hv,hu]
  exact hf a U ha

end Erdos749.Grove
