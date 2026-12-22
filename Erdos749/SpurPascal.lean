import Erdos749.SpurRank

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Spur
open Packets Fault Basalt
open Scree (labels labels_spec labels_pos labels_le free_iff)

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V I J : Finset ℕ}
variable {A : Set ℕ}

def growth (R h m : ℕ) := ∑ j ∈ range (h+1), m.choose j * R^j

@[simp] lemma growth_none (R m : ℕ) : growth R 0 m = 1 := by simp [growth]

@[simp] lemma growth_start (R h : ℕ) : growth R h 0 = 1 := by
  rw [growth,sum_range_succ']
  simp

lemma growth_next (R h m : ℕ) :
    growth R (h+1) (m+1) = growth R (h+1) m + R*growth R h m := by
  unfold growth
  rw [sum_range_succ',sum_range_succ' (n:=h+1) (f:=fun i => m.choose i * R^i)]
  simp [mul_sum]
  rw [add_right_comm _ 1,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [Nat.choose_succ_succ,pow_succ];ring

def budget (c M h m : ℕ) := 8*M*c * growth (8*M) h m

lemma budget_step (c M h m : ℕ) :
    budget c M (h+1) (m+1) = budget c M (h+1) m + 8*M*budget c M h m := by
  unfold budget
  rw [growth_next];ring

lemma Span.card (hi : Span I w) : I.card ≤ w := by
  rcases I.eq_empty_or_nonempty with h|h
  · simp [h]
  let a := I.min' h
  have ha : a ∈ I := min'_mem ..
  refine (card_le_card (t:=Ico a (a+w)) ?_).trans_eq ?_
  · intro n hn
    have := hi _ hn a ha
    exact mem_Ico.mpr ⟨min'_le _ _ hn,by omega⟩
  rw [Nat.card_Ico,Nat.add_sub_cancel_left]

lemma no_rows (hI : Ranked I c M 0) (hc : 0 < c) : I.card ≤ c := by
  apply Span.card
  intro n hn t ht
  obtain ⟨S,hS,he⟩ := hI n hn
  by_contra! h
  obtain ⟨s,hs,_⟩ := he t ht (by omega) h
  exact hS.not_gt (card_pos.mpr ⟨s,hs⟩)

def portion (a w t : ℕ) := (t-a)/w

lemma slice {a w j : ℕ} (hw : 0 < w) (ha : ∀ t ∈ I, a ≤ t) :
    Span (I.filter fun t => portion a w t = j) w := by
  intro n hn t ht
  obtain ⟨hn,en⟩ := mem_filter.mp hn
  obtain ⟨ht,et⟩ := mem_filter.mp ht
  have hl := ha n hn
  have hh := ha t ht
  unfold portion at *
  have he := Nat.div_add_mod (n-a) w
  have he' := Nat.div_add_mod (t-a) w
  rw [en] at he
  rw [et] at he'
  have := Nat.mod_lt (n-a) hw
  omega

lemma sum_pieces (hw : 0 < w)
    (hu : ∀ t ∈ I, t-a < R*w) (hp : ∀ j < R, (I.filter fun t => portion a w t = j).card ≤ K) :
    I.card ≤ R*K := by
  have he : Set.MapsTo (portion a w) I ↑(range R) := by
    intro t ht
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul hw).mpr (hu t ht))
  rw [card_eq_sum_card_fiberwise he]
  exact (sum_le_card_nsmul _ _ _ (fun j hj => hp _ (mem_range.mp hj))).trans_eq
    (by rw [smul_eq_mul,card_range])

end Erdos749.Spur
