import Erdos749.ReedVein

/-! Dissociation inside a support and absence of trades between two supports.
The forbidden list for one more prime has only two pairs of power sets. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

abbrev Bed := Finset Word
abbrev Twin := Bed × Bed

variable {s t a b : Bed} {p : Word} {d m : ℕ}

def Opposite (s t : Bed) : Prop :=
  ∀ a ⊆ s, ∀ b ⊆ t, weight a = weight b → a = ∅ ∧ b = ∅

theorem Opposite.symm (h : Opposite s t) : Opposite t s :=
  fun _ ha _ hb he => (h _ hb _ ha he.symm).symm

theorem Opposite.disjoint (h : Opposite s t) : Disjoint s t := by
  refine disjoint_left.mpr fun x hx hy => ?_
  exact singleton_ne_empty x (h _ (singleton_subset_iff.mpr hx) _
    (singleton_subset_iff.mpr hy) rfl).1

def gaps (s t : Bed) : Finset ℕ :=
  (s.powerset ×ˢ t.powerset).image fun pair => weight pair.1 - weight pair.2

def forbidden (x : Twin) : Finset ℕ := gaps x.1 x.1 ∪ gaps x.2 x.1

theorem gaps_card (hs : #s ≤ m) (ht : #t ≤ m) : #(gaps s t) ≤ 2^(m+m) := by
  refine card_image_le.trans ?_
  rw [card_product,card_powerset,card_powerset,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add hs ht)

theorem forbidden_card (hs : #s ≤ m) (ht : #t ≤ m) :
    #(forbidden (s,t)) ≤ 2^(m+m+1) := by
  rw [pow_succ,mul_two]
  exact (card_union_le _ _).trans (Nat.add_le_add (gaps_card hs hs) (gaps_card ht hs))

lemma in_gaps (ha : a ⊆ s) (hb : b ⊆ t) (he : weight a = weight b + d) :
    d ∈ gaps s t :=
  mem_image.mpr ⟨(a,b),mem_product.mpr ⟨mem_powerset.mpr ha,mem_powerset.mpr hb⟩,
    by change weight a - weight b = d; omega⟩

lemma fresh (h : p.natDegree ∉ gaps s s) : p ∉ s := by
  intro hp
  exact h (in_gaps (singleton_subset_iff.mpr hp) (empty_subset _) (by simp [weight]))

lemma nongap (h : p.natDegree ∉ gaps s t) (ha : a ⊆ s)
    (hb : b ⊆ insert p t) (hp : p ∈ b) : weight a ≠ weight b := by
  intro he
  exact h (in_gaps ha (subset_insert_iff.mp hb) (he.trans (sum_erase_add _ _ hp).symm))

lemma stays (ha : a ⊆ insert p s) (hp : p ∉ a) : a ⊆ s := by
  simpa [erase_eq_of_notMem hp] using subset_insert_iff.mp ha

theorem distinct.expand (hs : distinct s) (h : p.natDegree ∉ gaps s s) :
    distinct (insert p s) := by
  intro a ha b hb he
  have ha' := mem_powerset.mp ha
  have hb' := mem_powerset.mp hb
  by_cases hp : p ∈ a
  · by_cases hq : p ∈ b
    · have he' : weight (a.erase p) + p.natDegree = weight (b.erase p) + p.natDegree :=
        (sum_erase_add _ _ hp).trans (he.trans (sum_erase_add _ _ hq).symm)
      have hh := hs (mem_powerset.mpr (subset_insert_iff.mp ha'))
        (mem_powerset.mpr (subset_insert_iff.mp hb')) (Nat.add_right_cancel he')
      exact (insert_erase hp).symm.trans ((congrArg (insert p) hh).trans (insert_erase hq))
    · exact (nongap h (stays hb' hq) ha' hp he.symm).elim
  · by_cases hq : p ∈ b
    · exact (nongap h (stays ha' hp) hb' hq he).elim
    · exact hs (mem_powerset.mpr (stays ha' hp)) (mem_powerset.mpr (stays hb' hq)) he

theorem Opposite.expand (hs : Opposite s t) (h : p.natDegree ∉ gaps t s) :
    Opposite (insert p s) t := by
  intro a ha b hb he
  by_cases hp : p ∈ a
  · exact (nongap h hb ha hp he.symm).elim
  exact hs _ (stays ha hp) _ hb he

lemma weight_mono (h : a ⊆ s) : weight a ≤ weight s :=
  sum_le_sum_of_subset h

lemma beyond (h : weight s < d) : d ∉ gaps s t := by
  intro hd
  obtain ⟨⟨a,b⟩,hab,he⟩ := mem_image.mp hd
  exact (not_lt_of_ge ((Nat.sub_le _ _).trans
    (weight_mono (mem_powerset.mp (mem_product.mp hab).1)))) (he.symm ▸ h)

end Erdos749.Reed
