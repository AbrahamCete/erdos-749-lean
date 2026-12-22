import Erdos749.SpurPascal

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Spur
open Packets Fault Basalt
open Scree (labels labels_spec labels_pos labels_le free_iff)

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V I J : Finset ℕ}
variable {A : Set ℕ}

/-- A one-sided packing bound. In the first half there is no rank
saving; the other 8M pieces have all spent one rank. -/
theorem counted (hc : 0 < c) (hM : 0 < M) (hI : Ranked I c M h)
    (hi : Span I (8*M*(c*2^m))) : I.card ≤ budget c M h m := by
  induction m generalizing h I with
  | zero =>
    simpa [budget] using hi.card
  | succ m ih =>
    cases h with
    | zero =>
      simpa [budget] using (no_rows hI hc).trans
        (Nat.le_mul_of_pos_left c (by positivity : 0 < 8*M))
    | succ h =>
      rcases I.eq_empty_or_nonempty with hE|hE
      · simp [hE]
      let w := c*2^m
      have hw : 0 < w := by unfold w;positivity
      have hmw : 0 < 8*M*w := by positivity
      let a := I.min' hE
      have ha : a ∈ I := min'_mem ..
      have low (t) (ht : t ∈ I) : a ≤ t := min'_le _ _ ht
      let J := I.filter fun t => t < a+8*M*w
      let L := I.filter fun t => ¬ t < a+8*M*w
      have hJ : Span J (8*M*w) := by
        intro n hn t ht
        have := low t (mem_filter.mp ht).1
        have := (mem_filter.mp hn).2
        omega
      have hb : c ≤ 8*M*w := (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow).trans
        (Nat.le_mul_of_pos_left _ (by positivity))
      have ht (t) (ht : t ∈ L) : a+8*M*w ≤ t := le_of_not_gt (mem_filter.mp ht).2
      have hp (t) (hx : t ∈ L) : t-(a+8*M*w) < 8*M*w := by
        have hs := hi t (mem_filter.mp hx).1 a ha
        rw [pow_succ,← mul_assoc c,← mul_assoc (8*M)] at hs
        change t-a < 8*M*w*2 at hs
        omega
      have hx : L.card ≤ 8*M*budget c M h m := by
        refine sum_pieces hw hp (fun j _ => ?_)
        have hs := slice (j:=j) hw ht
        have hr : Ranked (L.filter fun t => portion (a+8*M*w) w t = j) c M h :=
          hI.spend hM ha ((filter_subset ..).trans (filter_subset ..)) hs hc hb
            (fun t ht' => by have := ht t (mem_filter.mp ht').1;omega)
        exact ih hr (hs.mono (Subset.refl _) (Nat.le_mul_of_pos_left _ (by positivity)))
      have he : J.card + L.card = I.card := card_filter_add_card_filter_not _
      rw [budget_step,← he]
      exact Nat.add_le_add (ih (hI.mono (filter_subset ..)) hJ) hx

variable {X : ℕ → Finset ℕ}

theorem counting (hM : 0 < M) (hl : Anchored X I M d)
    (ha : ∀ n ∈ I, ∃ S, S.card ≤ h ∧ Profile (X n) n b S)
    (hi : Span I (2^m)) :
    I.card ≤ budget (2*(b+d+2)) M h m :=
  counted (by positivity) hM (hl.ranked ha)
    (hi.mono (Subset.refl _) ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_mul_of_pos_left _ (by positivity))))

theorem forest (hM : 0 < M) (hl : Anchored X I M d)
    (ha : ∀ n ∈ I, Peaks (X n) n b ∧ height (X n) ≤ C)
    (hi : Span I (2^m)) :
    I.card ≤ budget (2*(b+d+2)) M (Nat.log 2 C) m := by
  apply counting hM hl _ hi
  intro n hn
  obtain ⟨hp,hc⟩ := ha n hn
  obtain ⟨S,hs,_,hS⟩ := profile (Scree.cardinal hp) hc hp (Subset.refl _)
  exact ⟨S,hs,hS⟩

end Erdos749.Spur
