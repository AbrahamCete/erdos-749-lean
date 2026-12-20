import Erdos749.ExposureSlot
import Erdos749.ExposureInner

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

variable {S T U A B : Bits} {p z : ℝ} {a b : ℕ → ℝ} {k g : ℕ}

def factorQ (p : ℝ) (a b : ℕ → ℝ) (T A B : Bits) (i : ℕ) :=
  if i ∈ T then both A B i p p else single A B i (a i) (b i)

def full (g k : ℕ) (z : ℝ) (S T : Bits) (p : ℝ) (a b : ℕ → ℝ) (v : Draw Pair) :=
  Guard S g z v ∧ ∀ A ⊆ S, ∀ B ⊆ S, A.card+B.card ≤ 2*k+1 →
    v.E (pairQ A B) = ∏ i ∈ S, factorQ p a b T A B i

lemma both_prod (hA : A ⊆ S) (hB : B ⊆ S) (u v : ℕ → ℝ) :
    ∏ i ∈ S, both A B i (u i) (v i) = (∏ i ∈ A, u i) * (∏ i ∈ B, v i) := by
  unfold both
  rw [prod_mul_distrib,prod_ite_mem,prod_ite_mem,inter_eq_right.mpr hA,inter_eq_right.mpr hB]

lemma initial {v : Draw Pair} (h : inside g k z T p v) : full g k z T T p a b v := by
  refine ⟨h.1,?_⟩
  intro A hA B hB hd
  rw [h.2 _ hA _ hB hd,← prod_const,← prod_const (s := B),← both_prod hA hB]
  exact prod_congr rfl fun _ hi => by simp [factorQ,hi]

lemma grow {i : ℕ} (hi : i ∉ S) (ht : T ⊆ S) (hz : Slot (a i) (b i))
    {v : Draw Pair} (hv : full g k z S T p a b v) :
    full g k z (insert i S) T p a b (v.bind (extend i (a i) (b i) hz)) := by
  refine ⟨⟨hv.1.1.bind (fun _ hx => extend_on hz hx hi),
    (hv.1.1.congr (f := fun x => (extend i _ _ hz x).E gone) (g := gone)
      (fun _ hx => extend_gone hz hx hi)).trans_le hv.1.2⟩,?_⟩
  intro A hA B hB hd
  have cut (C : Bits) (hC : C ⊆ insert i S) : C.erase i ⊆ S :=
    fun _ hj => (mem_insert.mp (hC (mem_erase.mp hj).2)).resolve_left (mem_erase.mp hj).1
  rw [Draw.bind_E,hv.1.1.congr (f := fun x => (extend i _ _ hz x).E (pairQ A B))
    (g := fun x => single A B i (a i) (b i)*pairQ (A.erase i) (B.erase i) x)
    (fun _ hx => extend_E hz hx hi A B),Draw.scale,hv.2 _ (cut A hA) _ (cut B hB)
      ((Nat.add_le_add card_erase_le card_erase_le).trans hd),prod_insert hi]
  have hn : i ∉ T := fun h => hi (ht h)
  congr 1
  · simp [factorQ,hn]
  · refine prod_congr rfl fun j hj => ?_
    have he : j ≠ i := fun h => hi (h ▸ hj)
    simp only [factorQ,single,both,mem_erase,he,ne_eq,not_false_eq_true,true_and]

lemma outer {v : Draw Pair} (ht : T ⊆ S) (hv : inside g k z T p v)
    (hz : ∀ i ∈ S, Slot (a i) (b i)) : ∃ w, full g k z S T p a b w := by
  suffices hh : ∀ U ⊆ S \ T, ∃ w, full g k z (T ∪ U) T p a b w by
    simpa [union_sdiff_of_subset ht] using hh _ (subset_refl _)
  intro U
  induction U using Finset.induction_on with
  | empty => intro; rw [union_empty]; exact ⟨_,initial hv⟩
  | @insert i U hi ih =>
    intro hU
    obtain ⟨h,h'⟩ := insert_subset_iff.mp hU
    obtain ⟨w,hw⟩ := ih h'
    obtain ⟨his,hit⟩ := mem_sdiff.mp h
    rw [union_insert]
    exact ⟨_,grow (by simp [hi,hit]) subset_union_left (hz i his) hw⟩

end Erdos749.Moment.Exposure
