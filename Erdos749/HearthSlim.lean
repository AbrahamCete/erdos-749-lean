import Erdos749.HearthPower

open Finset Filter Real AdditiveCombinatorics Erdos749.Packets
open scoped Classical Topology BigOperators Pointwise ComplexConjugate
noncomputable section
namespace Erdos749.Hearth

variable {a b d i j k l m n N M P D L T K C U B z t x y u H : ℕ} {A S R : Set ℕ}
  {F G X W V : Finset ℕ}
/-- Keep only one chosen pair per target; at large scales each
endpoint is at least one quarter of the target. -/
def core (t : ℕ) := Icc ((t+3)/4) (t-(t+3)/4)

lemma lists_core (S : Set ℕ) : Lists S core 4 := by
  filter_upwards [eventually_ge_atTop 8] with t ht _
  unfold core
  rw [Nat.card_Icc]
  exact ⟨fun _ h => (mem_Icc.mp h).2.trans (Nat.sub_le ..),by omega⟩

lemma cap_sub (h : A ⊆ S) (n : ℕ) : sumRep A n ≤ sumRep S n := by
  rw [sumRep_eq,sumRep_eq]
  exact card_le_card fun _ h' => mem_fibers.mpr ⟨(mem_fibers.mp h').1,
    h (mem_fibers.mp h').2.1,h (mem_fibers.mp h').2.2⟩

lemma slim (hs : S ⊆ A+A) (h : ∀ᶠ t in atTop, t ∈ S → Holds A core t) :
    ∃ B : Set ℕ, B ⊆ A ∧ S ⊆ B+B ∧
      ∀ᶠ n in atTop, (box B n).card ≤ 2*(box S (4*n)).card := by
  obtain ⟨T,ht⟩ := eventually_atTop.mp h
  have hh (t : ℕ) : ∃ x : ℕ, t ∈ S → x ≤ t ∧ x ∈ A ∧ t-x ∈ A ∧
      (T ≤ t → t ≤ 4*x ∧ t ≤ 4*(t-x)) := by
    by_cases h₁ : t ∈ S
    · by_cases h₂ : T ≤ t
      · obtain ⟨x,hx,hx',ha,hb⟩ := ht t h₂ h₁
        obtain ⟨hl,hu⟩ := mem_Icc.mp hx
        exact ⟨x,fun _ => ⟨hx',ha,hb,by omega⟩⟩
      · obtain ⟨x,hx,y,hy,he⟩ := Set.mem_add.mp (hs h₁)
        exact ⟨x,fun _ => ⟨by omega,hx,by rwa [show t-x=y by omega],by omega⟩⟩
    exact ⟨0,fun h => False.elim (h₁ h)⟩
  choose x hx using hh
  let y (t : ℕ) := t - x t
  let B := x '' S ∪ y '' S
  refine ⟨B,?_,?_,?_⟩
  · rintro a (⟨t,ht,rfl⟩|⟨t,ht,rfl⟩)
    · exact (hx t ht).2.1
    · exact (hx t ht).2.2.1
  · intro t hts
    exact Set.mem_add.mpr ⟨x t,.inl ⟨t,hts,rfl⟩,y t,.inr ⟨t,hts,rfl⟩,
      Nat.add_sub_of_le (hx t hts).1⟩
  · filter_upwards [eventually_ge_atTop T] with n hn
    have hu : box B n ⊆ (box S (4*n)).image x ∪ (box S (4*n)).image y := by
      intro a ha
      obtain ⟨ha,hh⟩ := mem_box.mp ha
      rcases hh with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
      · have := (hx t ht).2.2.2
        exact mem_union_left _ (mem_image_of_mem x (mem_box.mpr ⟨by omega,ht⟩))
      · have := (hx t ht).2.2.2
        unfold y at ha
        exact mem_union_right _ (mem_image_of_mem y (mem_box.mpr ⟨by omega,ht⟩))
    rw [two_mul]
    exact (card_le_card hu).trans ((card_union_le ..).trans
      (Nat.add_le_add card_image_le card_image_le))

end Erdos749.Hearth
