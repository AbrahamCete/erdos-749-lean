import Erdos749.CoralMobius

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

open Orchard

/-- A map on the large field that is represented by a sequence of finite maps. -/
def Local (h : S → S) :=
  ∃ f : ℕ → F → F, ∀ x : ℕ → F, lift (fun i => f i (x i)) = h (lift x)

namespace Local

variable {f g : S → S}

lemma id : Local (fun x => x) := ⟨fun _ x => x, fun _ => rfl⟩

lemma kon (y : S) : Local (fun _ => y) := by
  obtain ⟨a,rfl⟩ := repr y
  exact ⟨fun i _ => a i,fun _ => rfl⟩

lemma mul (h : Local f) (j : Local g) : Local (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := h; obtain ⟨b,hb⟩ := j
  refine ⟨fun i x => a i x * b i x, ?_⟩
  intro x; dsimp only; rw [← ha,← hb,← map_mul]; rfl

lemma pow (h : Local f) (m : ℕ) : Local (fun x => f x ^ m) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨fun i x => a i x ^ m, ?_⟩
  intro x; dsimp only; rw [← ha,← map_pow]; rfl

lemma turn (h : Local f) (q : Pace) (m : ℕ) :
    Local (fun x => q.turn m (f x)) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨fun i x => orbit 3 (q.step i*m) (a i x), ?_⟩
  intro x; dsimp only; rw [← ha,q.turn_lift]

lemma sum {ι : Type} (s : Finset ι) (h : ι → S → S) (H : ∀ i, Local (h i)) :
    Local (fun x => ∑ i ∈ s, h i x) := by
  choose v hv using H
  refine ⟨fun i x => ∑ j ∈ s, v j i x, ?_⟩
  intro x
  have he : (fun i => ∑ j ∈ s, v j i (x i)) =
      ∑ j ∈ s, (fun i => v j i (x i)) := by funext; rw [Finset.sum_apply]
  rw [he,map_sum]
  exact sum_congr rfl fun i _ => hv i x

lemma cell {q : Pace} {f : ℕ → F → F}
    (h : ∀ x : ℕ → F, lift (fun i => f i (x i)) = g (lift x))
    (hm : ∀ x ∈ q.field d, g x ∈ q.field 1) :
    ∀ᶠ i in W, ∀ x ∈ Orchard.cell 3 (q.step i*d), f i x ∈ Orchard.cell 3 (q.step i*1) := by
  by_contra! hh
  have ht := hh
  let good (i : ℕ) (x : F) :=
    x ∈ Orchard.cell 3 (q.step i*d) ∧ f i x ∉ Orchard.cell 3 (q.step i*1)
  have ex (i : ℕ) : ∃ x, (∃ y, good i y) → good i x := by
    by_cases h : ∃ y, good i y
    · exact ⟨h.choose,fun _ => h.choose_spec⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose x hx using ex
  have hh : ∀ᶠ i in W, good i (x i) := ht.mono fun i hi => hx i hi
  have he := hm (lift x) (q.fixed.mpr (hh.mono fun i hi => hi.1))
  rw [← h,q.fixed] at he
  obtain ⟨_,ha,hb⟩ := (he.and hh).exists
  exact hb.2 ha

end Local

namespace Pace
variable (q : Pace)

lemma local_read (hd : 0 < d) (j : ℕ) : Local (q.read hd j) := by
  unfold read vane trace
  refine Local.sum _ _ fun k => (Local.kon _).mul (Local.sum _ _ ?_)
  intro i
  exact ((Local.kon _).mul Local.id).turn q i

lemma local_value {ι : Type} (hd : 0 < d) (c : Slot ι d m → S) (a : ι) :
    Local (q.value hd c a) := by
  unfold value
  exact Local.sum _ _ fun r => ((q.local_read hd _).pow _).mul (Local.kon _)

end Pace

end Erdos749.Coral
