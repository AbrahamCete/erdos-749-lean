import Erdos749.ReefThin

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

open Pattern

variable {g : Pattern d n} {q : Pace} (a : Rig g q)

def Channel (b : Bool) (v : Ports g) (z : Fin n → S) (y : S) :=
  ∃ f : Fin n → S, PortWord v q f = y ∧
    ∀ i ∈ v.mask, InRoot g q i (f i) ∧ a.stratum b (i.val+1) (z i * f i)

set_option maxHeartbeats 600000 in
/-- Uniformly many projective incidences even after choosing a fibre
independently at every factor. The two sets of factors need not agree. -/
theorem incidence (hd : n ≤ d) (X : Set S) (f : Bool → S → S)
    (link : Rig.Link q f X d)
    (v : Bool → Ports g) (z : Bool → Fin n → S)
    (hz : ∀ b i, z b i ≠ 0 ∧ z b i ∈ q.field d)
    (h : ∀ x ∈ X, ∀ b, Channel a b (v b) (z b) (f b x)) :
    X.Countable := by
  by_contra hx
  choose! u hu he using h
  obtain ⟨Y,hY,hy,A,hA,ht,hf⟩ := narrow v (fun b x => u x b) hx
  obtain ⟨y,hyy⟩ : Y.Nonempty := by
    by_contra he
    rw [Set.not_nonempty_iff_eq_empty.mp he] at hy
    exact hy Set.countable_empty
  let offer (j : g.Row) (x : S) : Finset S :=
    if j.2.1 ∈ A j.1 then {z j.1 j.2.1 * u x j.1 j.2.1} else ∅
  obtain ⟨b,hb⟩ : ∃ b, 2 * due g (A b) ≤ due g (A true) + due g (A false) := by
    rcases le_total (due g (A true)) (due g (A false)) with h|h
    · exact ⟨true,by omega⟩
    · exact ⟨false,by omega⟩
  let frozen := (v b).mask \ A b
  let tags := glossary q d (z true) ∪ glossary q d (z false)
  let ctx := (link.ctx ∪ tags) ∪ readings g q frozen (u y b)
  let raw (x : S) := readings g q (A b) (u x b)
  apply hy
  refine q.focus_root g.pos a.generic a.b Y offer (tagged A) ?_ ?_ ?_
    ctx raw ?_ ?_ (N := rounds d) ?_ ?_
  · intro j x _
    unfold offer tagged; split <;> simp
  · intro j x hx s hs
    unfold offer at hs
    split at hs
    · rename_i hj
      rw [mem_singleton.mp hs]
      exact a.ready (he x (hY hx) j.1 j.2.1 (hA j.1 hj)).2 j.2.2
    · simp at hs
  · intro j x _
    by_cases hj : j.2.1 ∈ A j.1
    · refine (ht _ _ hj (u x j.1 j.2.1)).mono ?_
      rintro s ⟨hs,hn⟩
      simp only [offer,ite_eq_left hj,disjoint_singleton_left,mem_singleton,not_not] at hn
      exact ⟨hs,mul_left_cancel₀ (hz j.1 j.2.1).1 hn.symm⟩
    · simp [offer,hj]
  · intro x _
    rw [tagged_total]
    exact (readings_size q g _ _).trans hb
  · intro x hx L hl hc hr
    have hu' : q.clear L (f b x) := by
      rw [← hu x (hY hx) b]
      apply clear_prod
      intro i hi
      apply q.action_clear
      by_cases hj : i ∈ A b
      · exact readings_clear q (fun k hk => (he x (hY hx) b k (hA b hk)).1) hr hj
      · rw [hf b i hi hj x hx y hyy]
        exact readings_clear q
          (fun k hk => (he y (hY hyy) b k (mem_sdiff.mp hk).1).1)
          (fun r hr => hc r (mem_union_right _ hr))
          (show i ∈ frozen from mem_sdiff.mpr ⟨hi,hj⟩)
    have hlink := link.read x (hY hx) b L (fun k hk =>
      hc k (mem_union_left _ (mem_union_left _ hk))) hu'
    refine ⟨hlink.1,?_⟩
    intro j s hs
    unfold offer at hs
    split at hs
    · rename_i hj
      rw [mem_singleton.mp hs]
      have htag : q.clear L (z j.1 j.2.1) := by
        apply glossary_clear q g.pos (fun i => (hz j.1 i).2)
        intro r hr
        apply hc
        apply mem_union_left
        apply mem_union_right
        generalize j.1 = w at hr
        cases w
        · exact mem_union_right _ hr
        · exact mem_union_left _ hr
      have hp := hlink.2 j.1
      rw [← hu x (hY hx) j.1] at hp
      exact (htag.mul ((v j.1).read hl (fun i hi =>
        (he x (hY hx) j.1 i hi).1) hp (hA _ hj))).seen
    · simp at hs
  · have hh : ctx.card ≤ 4*d + (n*d+n*d) + d :=
      (card_union_le ..).trans (Nat.add_le_add
        ((card_union_le ..).trans (Nat.add_le_add link.room
          ((card_union_le ..).trans (Nat.add_le_add (glossary_size ..) (glossary_size ..)))))
        (readings_all ..))
    rw [g.rows]
    have := Nat.mul_le_mul_right d hd
    unfold rounds; rw [mul_assoc 2]; omega
  · intro j
    unfold tagged limit; split <;> simp; omega

end Erdos749.Reef
