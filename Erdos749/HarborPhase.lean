import Erdos749.TrellisSupply

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators
open Function
variable {G : Type} [AddCommGroup G] {s t : Finset G} {x y z : G} {C k v : ℕ}

def slide (s : Finset G) (x : G) : Finset G := s.map (Equiv.addRight x).toEmbedding

@[simp] lemma slide_card : (slide s x).card = s.card := card_map _

@[simp] lemma mem_slide : z ∈ slide s x ↔ z-x ∈ s := by
  rw [slide, Finset.mem_map]
  constructor
  · rintro ⟨a,ha,rfl⟩
    simpa
  · intro h
    exact ⟨_,h,sub_add_cancel z x⟩

lemma mixed_shift_le (s t : Finset G) (x y z : G) :
    mixed (slide s x) (slide t y) z ≤ mixed s t (z-(x+y)) := by
  apply card_le_card_of_injOn (fun a => a-x)
  · intro a ha
    obtain ⟨hs,ht⟩ := mem_meet.mp ha
    refine mem_meet.mpr ⟨mem_slide.mp hs, ?_⟩
    rw [show z-(x+y)-(a-x) = z-a-y by abel]
    exact mem_slide.mp ht
  · exact (Equiv.subRight x).injective.injOn

lemma mixed_shift (s t : Finset G) (x y z : G) :
    mixed (slide s x) (slide t y) z = mixed s t (z-(x+y)) := by
  apply le_antisymm (mixed_shift_le _ _ _ _ _)
  apply card_le_card_of_injOn (fun a => a+x)
  · intro a ha
    obtain ⟨hs,ht⟩ := mem_meet.mp ha
    apply mem_meet.mpr
    rw [mem_slide, mem_slide, add_sub_cancel_right]
    exact ⟨hs, by rwa [show z - (a+x) - y = z - (x+y) - a by abel]⟩
  · exact (Equiv.addRight x).injective.injOn

lemma mixed_hit : 0 < mixed s t z ↔ ∃ x ∈ s, ∃ y ∈ t, x+y = z := by
  rw [mixed, card_pos]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨hs,ht⟩ := mem_meet.mp ha
    exact ⟨a,hs,z-a,ht,add_sub_cancel ..⟩
  · rintro ⟨a,ha,b,hb,rfl⟩
    exact ⟨a,mem_meet.mpr ⟨ha,by simpa⟩⟩

variable [Fintype G]

lemma mixed_avg (s t : Finset G) :
    (𝔼 z, (mixed s t z : ℝ)) = (s.card : ℝ)*t.card/Fintype.card G := by
  simp only [mixed, meet, ← tick_total, avg_sum]
  have h (x : G) : (𝔼 z, tick (z-x ∈ t)) = t.card / (Fintype.card G : ℝ) := by
    trans 𝔼 z, tick (z ∈ t)
    · exact Fintype.expect_equiv (Equiv.subRight x) _ _ fun _ => rfl
    · rw [expect_eq_sum_div_card, tick_total, card_univ]
      simp
  simp only [h, sum_const, nsmul_eq_mul, mul_div_assoc]

end Erdos749.Harbor
