import Erdos749.ApexScreen

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

lemma new_trail (ha : Loose T (insert a W) a) (hb : Loose T (insert b W) b)
    (hy : Y ⊆ W) (hm : m ∈ T) :
    trail (insert a (insert b Y)) (insert a (insert b Y)) m =
      if a+b=m then insert a (insert b (trail Y Y m)) else trail Y Y m := by
  have ha' (x) (hx : x ∈ Y) : a+x ≠ m := ha m hm x (mem_insert_of_mem (hy hx))
  have hb' (x) (hx : x ∈ Y) : b+x ≠ m := hb m hm x (mem_insert_of_mem (hy hx))
  have ha₀ := ha m hm a (mem_insert_self _ _)
  have hb₀ := hb m hm b (mem_insert_self _ _)
  ext i
  simp only [mem_trail,mem_insert]
  split <;> simp only [mem_insert,mem_trail] <;> grind

lemma new_cross (ha : Loose T (insert a W) a) (hb : Loose T (insert b W) b)
    (hx : X ⊆ W) (hm : m ∈ T) :
    trail (insert a (insert b Y)) X m = trail Y X m := by
  have ha' (x) (hh : x ∈ X) : a+x ≠ m := ha m hm x (mem_insert_of_mem (hx hh))
  have hb' (x) (hh : x ∈ X) : b+x ≠ m := hb m hm x (mem_insert_of_mem (hx hh))
  ext i
  simp only [mem_trail,mem_insert]
  grind

lemma Fresh.size (h : Fresh (W ∪ Y) T n a b) :
    (insert a (insert b Y)).card = Y.card+2 := by
  have ha : a ∉ Y := fun g => h.left (mem_union_right _ g)
  have hb : b ∉ Y := fun g => h.right (mem_union_right _ g)
  simp [ha,hb,h.lt.ne]

lemma Fresh.more (h : Fresh (W ∪ Y) T n a b) (hm : m ∈ T) :
    (trail (insert a (insert b Y)) (insert a (insert b Y)) m).card =
      (trail Y Y m).card + if m=n then 2 else 0 := by
  have ha : a ∉ trail Y Y m := fun g => h.left (mem_union_right _ (mem_trail.mp g).1)
  have hb : b ∉ trail Y Y m := fun g => h.right (mem_union_right _ (mem_trail.mp g).1)
  rw [new_trail h.la h.lb subset_union_right hm,h.sum]
  by_cases he : n=m
  · simp [he,ha,hb,h.lt.ne]
  simp [he,Ne.symm he]

def Unique (Y T : V) := ∀ n ∈ T, ∀ m ∈ T, ∀ i ∈ trail Y Y n, i ∈ trail Y Y m → n=m

lemma Fresh.unique (h : Fresh (W ∪ Y) T n a b) (hu : Unique Y T) :
    Unique (insert a (insert b Y)) T := by
  intro t ht k hk i
  rw [new_trail h.la h.lb subset_union_right ht,new_trail h.la h.lb subset_union_right hk]
  have hi : ∀ u, i ∈ trail Y Y u → i ∈ Y := fun _ h => (mem_trail.mp h).1
  have ha : a ∉ Y := fun g => h.left (mem_union_right _ g)
  have hb : b ∉ Y := fun g => h.right (mem_union_right _ g)
  have he := hu t ht k hk i
  split_ifs <;> grind

lemma small_step (a b Y m) (hm : m ∉ plus Y Y) :
    (trail (insert a (insert b Y)) (insert a (insert b Y)) m).card ≤ 4 := by
  have he : trail (insert a (insert b Y)) (insert a (insert b Y)) m ⊆
      {a,b} ∪ {m-a,m-b} := by
    intro i hi
    obtain ⟨hi,j,hj,h⟩ := mem_trail.mp hi
    have hu : i ∉ Y ∨ j ∉ Y := by
      by_contra! h'
      exact hm (mem_image₂.mpr ⟨i,h'.1,j,h'.2,h⟩)
    simp only [mem_insert,mem_union,mem_singleton] at *
    grind
  exact (card_le_card he).trans ((card_union_le _ _).trans (Nat.add_le_add card_le_two card_le_two))

structure Quiet (W T Y : V) (z : ℕ) : Prop where
  separate : Disjoint W Y
  cross : ∀ m ∈ T, trail Y W m = ∅
  unique : Unique Y T
  sparse : ∀ m ∉ T, (trail Y Y m).card ≤ 4
  touches : ∀ m, (trail Y W m).card ≤ 4
  heat : (hot W Y).card ≤ Y.card*z^6

lemma quiet_empty (W T z) : Quiet W T ∅ z := by
  have h (m) : trail ∅ W m = ∅ := by simp [trail]
  have he (m) : trail ∅ ∅ m = ∅ := by simp [trail]
  exact ⟨by simp,fun _ _ => h _,by simp [Unique,he],by simp [he],by simp [h],
    by simp [hot,plus]⟩

lemma Room.extend (h : Room W Y T z) (hu : Quiet W T Y z) (hn : n ∈ T) (hk : z^20 ≤ n) :
    ∃ a b, Fresh (W ∪ Y) T n a b ∧ Quiet W T (insert a (insert b Y)) z := by
  obtain ⟨a,b,hf,ha,hb,la,lb⟩ := h.pick hn hk
  have ha' : a ∉ Y := fun g => hf.left (mem_union_right _ g)
  have hb' : b ∉ Y := fun g => hf.right (mem_union_right _ g)
  refine ⟨a,b,hf,?_,?_,hf.unique hu.unique,?_,?_,hot_step ha hb hu.heat ha' hb' hf.lt.ne⟩
  · have hh := hf.left
    have hg := hf.right
    have he := hu.separate
    simp only [mem_union,not_or] at hh hg
    simp [hh.1,hg.1,he]
  · intro m hm
    rw [new_cross hf.la hf.lb subset_union_left hm]
    exact hu.cross _ hm
  · intro m hm
    by_cases he : m ∈ plus Y Y
    · have hq : m ∈ traps W Y T := mem_union_left _ (mem_union_right _ he)
      have he' : a+b ≠ m := by rw [hf.sum];exact fun g => hm (g ▸ hn)
      rw [new_trail la lb subset_union_right hq]
      simpa [he'] using hu.sparse _ hm
    exact small_step _ _ _ _ he
  intro m
  by_cases he : m ∈ hot W Y
  · have hq : m ∈ traps W Y T := mem_union_right _ he
    rw [new_cross la lb subset_union_left hq]
    exact hu.touches _
  exact (trail_step _ _ _ _ _).trans (Nat.add_le_add_right (not_hot he) 2)

end Erdos749.Moment.Apex
