import Erdos749.SpurJump

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Spur
open Packets Fault Basalt
open Scree (labels labels_spec labels_pos labels_le free_iff)

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V I J : Finset ℕ}
variable {A : Set ℕ}

def Spaced (S : Finset ℕ) (v : ℕ) :=
  ∀ s ∈ S, v + ∑ j ∈ S with j < s, (j+1) ≤ s

lemma Spaced.prepend (hv : v ≤ r) (hu : ∀ s ∈ S, v+r+1 ≤ s)
    (hs : Spaced S (v+r+1)) : Spaced (insert r S) v := by
  have hr : r ∉ S := fun h => by have := hu _ h;omega
  intro s h
  rcases mem_insert.mp h with rfl|h'
  · have hh : {j ∈ insert s S | j < s} = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hi,hl⟩ := mem_filter.mp hi
      rcases mem_insert.mp hi with rfl|hm
      · omega
      · have := hu _ hm;omega
    simpa [hh]
  · have hh : r < s := by have := hu _ h';omega
    rw [filter_insert,ite_eq_left hh,sum_insert (by simp [hr])]
    have := hs _ h'
    omega

def Controls (F : Finset ℕ) (S : Finset ℕ) (v : ℕ) :=
  ∀ r, Falls F v r → ∃ s ∈ S, s ≤ r ∧ F.card < 2^(4*s+3)*labels F r

/-- At most one new breakpoint per factor of two of the cap. The
restriction to surviving origins is used only to choose the next
breakpoint; all witnesses and conclusions refer to the ambient F. -/
theorem descend (hC : height G < 2^(h+1)) (hg : G ⊆ F) (hn : G.Nonempty)
    (hu : F.card ≤ 2^(2*v)*G.card) :
    ∃ S, S.card ≤ h ∧ Spaced S v ∧ Controls F S v := by
  have hf : F.Nonempty := hn.mono hg
  induction h generalizing G v with
  | zero =>
    refine ⟨∅,by simp,by simp [Spaced],?_⟩
    intro r hr
    obtain ⟨U,_,⟨x,hx⟩,_,hh⟩ := hr.advance hg hn hu
    have := height_pos hx
    norm_num at hC
    omega
  | succ k ih =>
    by_cases he : ∃ r, Falls F v r
    · let r := Nat.find he
      have hr : Falls F v r := Nat.find_spec he
      have hv := hr.start hf
      obtain ⟨U,hU,hU',hc,hd⟩ := hr.advance hg hn hu
      have hh : height U < 2^(k+1) := by
        rw [pow_succ 2 (k+1)] at hC;omega
      obtain ⟨S,hS,hp,hq⟩ := ih hh (hU.trans hg) hU' hc
      have hi (s) (hs : s ∈ S) : v+r+1 ≤ s :=
        (Nat.le_add_right ..).trans (hp _ hs)
      refine ⟨insert r S,(card_insert_le ..).trans (Nat.succ_le_succ hS),
        hp.prepend hv hi,?_⟩
      intro t ht
      by_cases hj : Falls F (v+r+1) t
      · obtain ⟨s,hs,hu,hl⟩ := hq t hj
        exact ⟨s,mem_insert_of_mem hs,hu,hl⟩
      · refine ⟨r,mem_insert_self ..,Nat.find_min' he ht,?_⟩
        exact (lt_of_not_ge hj).trans_le
          (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
    · exact ⟨∅,by simp,by simp [Spaced],fun r hr => (he ⟨r,hr⟩).elim⟩

end Erdos749.Spur
