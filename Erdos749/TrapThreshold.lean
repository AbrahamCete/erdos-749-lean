import Erdos749.TrapGreedy

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

def grow (hd : ∀ n, sumRep D n ≤ 3) : ℕ → {F // Candidate D F}
  | 0 => ⟨∅,Candidate.empty D⟩
  | m+1 =>
    let h := Candidate.next hd (grow hd m).property
    ⟨h.choose,h.choose_spec.2.2⟩

def choice (hd : ∀ n, sumRep D n ≤ 3) (m : ℕ) := (grow hd m).val

lemma choice_step (hd : ∀ n, sumRep D n ≤ 3) (m : ℕ) :
    choice hd m ⊆ choice hd (m+1) ∧ (choice hd (m+1)).card = (choice hd m).card+1 := by
  have hh := (Candidate.next hd (grow hd m).property).choose_spec
  exact ⟨hh.1,hh.2.1⟩

lemma choice_size (hd : ∀ n, sumRep D n ≤ 3) (m : ℕ) : (choice hd m).card = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [(choice_step hd m).2,ih]

theorem below_four (hd : ∀ n, sumRep D n ≤ 3) :
    ∃ B : Set ℕ, compatible D B 2 ∧ (∀ n, sumRep B n ≤ 2) ∧
      ∀ m : ℕ, m ≤ (box B (64*m^4)).card := by
  have hm := monotone_nat_of_le_succ (fun i => (choice_step hd i).1)
  refine ⟨total (choice hd),?_,?_,?_⟩
  · apply compatible.of_test
    intro T n ht hn
    obtain ⟨i,hi⟩ := catches hm ht
    exact (grow hd i).property.mix.test (fun _ hx => hi hx) hn
  · apply total_cap hm
    intro i n
    have hh : compatible (choice hd i) (choice hd i) 2 := by
      intro t
      rw [self]
      exact (grow hd i).property.sidon.cap t
    exact hh.finite n
  · intro m
    have hh : choice hd m ⊆ range (64*m^4) := by
      have h := (grow hd m).property.size
      change choice hd m ⊆ range (64*(choice hd m).card^4) at h
      rwa [choice_size] at h
    have hu : choice hd m ⊆ box (total (choice hd)) (64*m^4) :=
      fun x hx => mem_box.mpr ⟨mem_range.mp (hh hx),m,hx⟩
    exact (choice_size hd m).symm.le.trans (card_le_card hu)

/-- Already testing mixed cap two separates ordered self caps
three and four. The small explicit witness m=256 suffices. -/
theorem threshold (c : ℕ) :
    (∃ D : Set ℕ, (∀ n, sumRep D n ≤ c) ∧ ∀ B : Set ℕ, compatible D B 2 →
        ∀ u s : ℕ, (window B u (2^s)).card ≤ 1+5*s) ↔ 4 ≤ c := by
  constructor
  · rintro ⟨D,h₁,h₂⟩
    by_contra! h
    obtain ⟨B,hb,_,hc⟩ := below_four (D := D) (fun n => (h₁ n).trans (by omega))
    have ht := h₂ B hb 0 38
    rw [window_zero] at ht
    have hu := hc 256
    rw [show 64*256^4 = (2:ℕ)^38 by norm_num] at hu
    omega
  · intro h
    obtain ⟨D,hD,_,_,hl⟩ := obstruction
    refine ⟨D,fun n => (hD n).trans h,fun B hb u s => ?_⟩
    simpa using hl 1 B hb u s

end Erdos749.Trap
