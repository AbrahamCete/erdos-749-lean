import Erdos749.TrapSharp

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

def head (F : Finset ℕ) (s : ℕ) := F.filter (· < s)

lemma head_sub (F : Finset ℕ) (s : ℕ) : head F s ⊆ range s :=
  fun _ hx => mem_range.mpr (mem_filter.mp hx).2

lemma code_mod (F : Finset ℕ) (s : ℕ) : code F % 16^s = code (head F s) := by
  have hh : 16^s ∣ code (F.filter (fun i => ¬i < s)) :=
    dvd_sum fun _ h => dvd_mul_of_dvd_right
      (Nat.pow_dvd_pow _ (not_lt.mp (mem_filter.mp h).2)) _
  obtain ⟨r,hr⟩ := hh
  have ht : code F = code (head F s)+16^s*r := by
    rw [← hr]
    exact (sum_filter_add_sum_filter_not F (· < s) _).symm
  rw [ht,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (code_lt (head_sub F s))]

lemma code_sum_mod (F G : Finset ℕ) (s : ℕ) :
    (code F+code G)%16^s = code (head F s)+code (head G s) := by
  rw [Nat.add_mod,code_mod,code_mod]
  have h (U : Finset ℕ) : code (head U s) ≤ code (range s) :=
    sum_le_sum_of_subset_of_nonneg (head_sub _ _) fun _ _ _ => Nat.zero_le _
  exact Nat.mod_eq_of_lt (by have := h F; have := h G; have := full_code s; omega)

lemma support_bound (he : code F + code G = code T + code U) : F ⊆ T ∪ U := by
  intro i hi
  by_contra h
  have hl (X : Finset ℕ) (hx : i ∉ X) : code (head X (i+1)) < 16^i := by
    apply code_lt
    intro x h'
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h'
    have hh : x ≠ i := fun e => hx (e ▸ h₁)
    exact mem_range.mpr (by omega)
  have ht := hl T fun hx => h (mem_union_left _ hx)
  have hu := hl U fun hx => h (mem_union_right _ hx)
  have hf : 4*16^i ≤ code (head F (i+1)) :=
    single_le_sum (f := fun j => 4*16^j) (fun _ _ => Nat.zero_le _)
      (mem_filter.mpr ⟨hi,Nat.lt_succ_self _⟩)
  have hm := congrArg (· % 16^(i+1)) he
  rw [code_sum_mod,code_sum_mod] at hm
  omega

theorem words_cap (k n : ℕ) : sumRep (words k) n ≤ 2^(2*k) := by
  rw [← self]
  suffices hh : compatible (words k) (words k) (2^(2*k)) from hh _
  apply compatible.of_test
  intro X n hx ht
  by_cases hn : X.Nonempty
  · obtain ⟨a,ha⟩ := hn
    obtain ⟨T,hT,h₁⟩ := hx a ha
    obtain ⟨U,hU,h₂⟩ := (ht a ha).2
    have hu : X ⊆ (T ∪ U).powerset.image code := by
      intro x h
      obtain ⟨F,_,hf⟩ := hx x h
      obtain ⟨G,_,hg⟩ := (ht _ h).2
      have := (ht x h).1
      have := (ht a ha).1
      exact mem_image.mpr ⟨F,mem_powerset.mpr
        (support_bound (G := G) (by omega)),hf⟩
    refine (card_le_card hu).trans (card_image_le.trans ?_)
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by decide)
      ((card_union_le _ _).trans (by omega))
  · simp [not_nonempty_iff_eq_empty.mp hn]

theorem sharp_bounded :
    ∃ D : Set ℕ, (∀ n, sumRep D n ≤ 4) ∧ ∀ k : ℕ,
      (∀ B : Set ℕ, compatible D B (k+1) →
        ∀ u s : ℕ, (window B u (2^s)).card ≤ (1+5*s)^k) ∧
      (∃ B : Set ℕ, compatible D B (k+1) ∧ (∀ n, sumRep B n ≤ 2^(2*k)) ∧
        ∀ s : ℕ, s.choose k ≤ (box B (2^(4*s))).card) := by
  obtain ⟨D,h₁,h₂,_,hu⟩ := obstruction
  exact ⟨D,h₁,fun k =>
    ⟨hu k,words k,words_compatible h₂ k,words_cap k,fun _ => words_many _ _⟩⟩

end Erdos749.Trap
