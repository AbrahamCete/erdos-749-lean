import Erdos749.ApexEdges

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

def diff (D Y : V) : M →ₗ[ℝ] ℝ where
  toFun f := ∑ Z ∈ Y.powerset, (-1:ℝ)^Z.card * f (D ∪ Z)
  map_add' _ _ := by simp [mul_add,sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    exact sum_congr rfl fun _ _ => by ring

lemma diff_cong {f g : M} (h : ∀ F, D ⊆ F → F ⊆ D ∪ Y → f F = g F) :
    diff D Y f = diff D Y g := by
  refine sum_congr rfl fun Z hz => ?_
  rw [h _ subset_union_left (union_subset_union Subset.rfl (mem_powerset.mp hz))]

lemma diff_insert (D) (ha : a ∉ Y) (f : M) :
    diff D (insert a Y) f = diff D Y (fun F => f F - f (insert a F)) := by
  simp only [diff,LinearMap.coe_mk,AddHom.coe_mk,sum_powerset_insert ha,mul_sub,sum_sub_distrib,
    union_insert]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun Z hz => ?_
  have h : a ∉ Z := fun he => ha (mem_powerset.mp hz he)
  rw [card_insert_of_notMem h,pow_succ]
  ring

lemma diff_flat {f : M} (ha : a ∈ Y)
    (h : ∀ F ⊆ D ∪ Y, f (insert a F) = f F) : diff D Y f = 0 := by
  rw [← insert_erase ha,diff_insert D (notMem_erase _ _) f]
  refine sum_eq_zero fun Z hz => ?_
  have he : D ∪ Z ⊆ D ∪ Y := union_subset_union Subset.rfl ((mem_powerset.mp hz).trans
    (erase_subset _ _))
  simp [h _ he]

lemma diff_small (hc : X.card < Y.card) : diff D Y (Marked.test X) = 0 := by
  obtain ⟨i,hi,hx⟩ := not_subset.mp (show ¬ Y ⊆ X from fun h => hc.not_ge (card_le_card h))
  apply diff_flat hi
  intro F _
  have he : X ⊆ insert i F ↔ X ⊆ F := by
    simp only [Finset.subset_iff,mem_insert]
    grind
  simp [Marked.test,he]

def Loose (T W : V) (a : ℕ) := ∀ n ∈ T, ∀ b ∈ W, a+b ≠ n

lemma Loose.add (hl : Loose T W a) (ha : a ∈ W) (hf : F ⊆ W) (hx : a ∉ X) :
    vacant T X (insert a F) = vacant T X F := by
  have he : X ⊆ insert a F ↔ X ⊆ F := by
    simp only [Finset.subset_iff,mem_insert]
    grind
  have hh : Omit T (insert a F) ↔ Omit T F := by
    refine ⟨fun h => h.sub (subset_insert _ _),?_⟩
    intro h n hn i hi j hj
    rcases mem_insert.mp hi with rfl|hii
    · exact hl n hn j (insert_subset ha hf hj)
    rcases mem_insert.mp hj with rfl|hj
    · rw [add_comm]
      exact hl n hn i (hf hii)
    exact h n hn i hii j hj
  simp [vacant,he,hh]

lemma diff_loose (ha : a ∈ Y) (hx : a ∉ X) (hl : Loose T (D ∪ Y) a) :
    diff D Y (vacant T X) = 0 := by
  exact diff_flat ha fun _ hf => hl.add (mem_union_right _ ha) hf hx

lemma diff_begin (hx : Disjoint D X) (h : Omit T (D ∪ X)) :
    diff D X (vacant T X) = (-1:ℝ)^X.card := by
  change (∑ Z ∈ X.powerset, (-1:ℝ)^Z.card * vacant T X (D ∪ Z)) = _
  rw [sum_eq_single_of_mem X (mem_powerset.mpr Subset.rfl)]
  · simp [vacant,h,subset_union_right]
  intro Z hz hz'
  have hn : ¬ X ⊆ D ∪ Z := by
    intro hh
    apply hz'
    refine Subset.antisymm (mem_powerset.mp hz) fun i hi => ?_
    exact (mem_union.mp (hh hi)).resolve_left (fun g => disjoint_left.mp hx g hi)
  simp [vacant,hn]

structure Fresh (W T : V) (n a b : ℕ) : Prop where
  ht : n ∈ T
  sum : a+b=n
  lt : a<b
  left : a ∉ W
  right : b ∉ W
  la : Loose T (insert a W) a
  lb : Loose T (insert b W) b

lemma Fresh.step (h : Fresh (D ∪ Y) T n a b) (hx : X ⊆ D ∪ Y) :
    diff D (insert a (insert b Y)) (vacant T X) = -diff D Y (vacant T X) := by
  have ha : a ∉ insert b Y := by simp [h.lt.ne,show a ∉ Y from fun u => h.left (mem_union_right _ u)]
  have hb : b ∉ Y := fun u => h.right (mem_union_right _ u)
  rw [diff_insert D ha, diff_insert D hb,← map_neg]
  apply diff_cong
  intro F _ hf
  have he := h.la.add (mem_insert_self _ _) (hf.trans (subset_insert _ _)) (fun g => h.left (hx g))
  have hg := h.lb.add (mem_insert_self _ _) (hf.trans (subset_insert _ _)) (fun g => h.right (hx g))
  have hh : ¬ Omit T (insert a (insert b F)) := fun g =>
    g _ h.ht _ (by simp) _ (by simp) h.sum
  have hu : vacant T X (insert a (insert b F)) = 0 := by simp [vacant,hh]
  simp only [he,hg,hu,Pi.neg_apply]
  ring

end Erdos749.Moment.Apex
