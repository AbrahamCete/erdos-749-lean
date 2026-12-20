import Erdos749.PrismSparse

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Prism

open Exposure

/-! Add dummy slots to reach the reference intensity, never
changing the probabilities on the slots read out. The only possible
coverage cost is the expected number of discarded hits. -/

variable {k g : ℕ} {u Z : ℝ} {a b : ℕ → ℝ} {S T : Bits}

def clip (S : Bits) (x : Exposure.Pair) : Exposure.Pair := (x.1 ∩ S,x.2 ∩ S)

lemma clipped_query {A B : Bits} (hA : A ⊆ S) (hB : B ⊆ S) (x : Exposure.Pair) :
    pairQ A B (clip S x) = pairQ A B x := by
  simp [pairQ,clip,query,Finset.subset_inter_iff,hA,hB]

def paid (T : Bits) (x : Exposure.Pair) := ∑ i ∈ T, pairQ {i} {i} x

lemma pay (x : Exposure.Pair) (h : x.1 ⊆ S ∪ T) :
    gone (clip S x) ≤ gone x + paid T x := by
  have hp (i) (_ : i ∈ T) : 0 ≤ pairQ {i} {i} x := by
    unfold pairQ query
    split_ifs <;> norm_num
  have hh : 0 ≤ paid T x := sum_nonneg hp
  by_cases he : (x.1 ∩ x.2).card = 0
  · simp only [gone,he,↓reduceIte]
    split <;> linarith
  by_cases hc : ((clip S x).1 ∩ (clip S x).2).card = 0
  · obtain ⟨i,hi⟩ := card_pos.mp (Nat.pos_of_ne_zero he)
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hi
    have ht : i ∈ T := by
      rcases mem_union.mp (h h₁) with hs|ht
      · have : i ∈ (clip S x).1 ∩ (clip S x).2 :=
          mem_inter.mpr ⟨mem_inter.mpr ⟨h₁,hs⟩,mem_inter.mpr ⟨h₂,hs⟩⟩
        exact (ne_of_gt (card_pos.mpr ⟨i,this⟩) hc).elim
      exact ht
    have hu : pairQ {i} {i} x ≤ paid T x := single_le_sum hp ht
    simpa [gone,hc,he,pairQ,query,h₁,h₂] using hu
  simp [gone,hc,he,hh]

lemma restrict {w : Draw Exposure.Pair} (hk : 0 < k) (h : Exact g k Z a b (S ∪ T) w) :
    Exact g k (Z+∑ i ∈ T, a i*b i) a b S (w.map (clip S)) := by
  refine ⟨⟨h.1.1.map (fun x hx =>
    ⟨inter_subset_right,inter_subset_right,(card_le_card
       (inter_subset_inter (inter_subset_left (s₂ := S)) (inter_subset_left (s₂ := S)))).trans
         hx.2.2⟩),?_⟩,?_⟩
  · have hh : w.E (paid T) = ∑ i ∈ T, a i*b i := by
      unfold paid
      rw [w.sum_E]
      refine sum_congr rfl fun i hi => ?_
      have hs : {i} ⊆ S ∪ T := singleton_subset_iff.mpr (mem_union_right _ hi)
      rw [h.2 _ hs _ hs (by simp; omega),prod_singleton,prod_singleton]
    rw [Draw.map_E]
    calc
      _ ≤ w.E (gone + paid T) := h.1.1.mono fun x hx => pay x hx.1
      _ ≤ _ := by rw [map_add,hh]; exact add_le_add_left h.1.2 _
  intro A hA B hB hc
  rw [Draw.map_E]
  simpa only [clipped_query hA hB] using h.2 A (hA.trans subset_union_left)
    B (hB.trans subset_union_left) hc

lemma fill (z : Params k g u Z) (hk : 0 < k) (S : Bits) (h : Blend a b z.p)
    (hu : ∑ i ∈ S, a i*b i ≤ u) :
    ∃ d, Exact g k (Z+(u-∑ i ∈ S, a i*b i)) a b S d := by
  let L := u-∑ i ∈ S, a i*b i
  have hp : 0 ≤ L := sub_nonneg.mpr hu
  have hz := z.p0
  obtain ⟨j,hj⟩ := exists_nat_gt (L/(z.p/2)^2)
  have hj' : 0 < (j:ℝ) := lt_of_le_of_lt (by positivity) hj
  let T := Ico (S.sup id+1) (S.sup id+1+j)
  have hd : Disjoint S T := by
    refine disjoint_left.mpr fun i hi ht => ?_
    have h₁ : i ≤ S.sup id := le_sup (f := id) hi
    have h₂ := (mem_Ico.mp ht).1
    omega
  have ht : T.card = j := by simp [T]
  let c := √(L/j)
  have hc : 0 ≤ c ∧ c ≤ z.p/2 := by
    refine ⟨by positivity,Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩⟩
    rw [div_le_iff₀ hj',mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp hj).le
  let f (a : ℕ → ℝ) (i : ℕ) := if i ∈ T then c else a i
  have ha (v : ℕ → ℝ) (i) (hi : i ∈ S) : f v i = v i :=
    ite_eq_right (disjoint_left.mp hd hi)
  have he : ∑ i ∈ T, f a i*f b i = L := by
    rw [sum_congr rfl (g := fun _ => c^2) (fun i hi => by simp [f,hi,sq]),sum_const,ht,nsmul_eq_mul]
    rw [show c^2 = L/j by exact Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hj'.ne']
  have hb : Blend (f a) (f b) z.p :=
    ⟨h.pos,h.small,fun i => by unfold f; split; exact hc; exact h.left i,
     fun i => by unfold f; split; exact hc; exact h.right i⟩
  obtain ⟨w,hw⟩ := z.draw (S ∪ T) hb (by
    rw [sum_union hd,he,sum_congr rfl (g := fun i => a i*b i)
      (fun i hi => by rw [ha a i hi,ha b i hi])]
    unfold L
    rw [add_sub_cancel,sub_self,abs_zero]
    exact div_pos z.a0 (by norm_num))
  have hr := restrict (S := S) (T := T) hk hw
  rw [he] at hr
  refine ⟨_,hr.1,fun A hA B hB hAB => ?_⟩
  rw [hr.2 A hA B hB hAB,prod_congr rfl (fun i hi => ha a i (hA hi)),
    prod_congr rfl (fun i hi => ha b i (hB hi))]

end Erdos749.Moment.Prism
