import Erdos749.FourthStage

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Fourth

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {p q t L : ℕ} {V : Finset ℕ}

/-! The upper player can give just one infinite Sidon response,
with critical mass at every prescribed superquadratic cutoff. -/

variable {f : ℕ → ℕ}

structure calendar (f : ℕ → ℕ) : Prop where
  start : 8 ≤ f 0
  next : ∀ i, 8*f i^2 ≤ f (i+1)

lemma calendar.strict (hf : calendar f) : StrictMono f := by
  have hh (i : ℕ) : 8 ≤ f i := by
    induction i with
    | zero => exact hf.start
    | succ i ih => exact le_trans (by nlinarith) (hf.next i)
  apply strictMono_nat_of_lt_succ
  intro i
  exact lt_of_lt_of_le (by have := hh i; nlinarith) (hf.next i)

lemma calendar.step (hf : calendar f) (i : ℕ) :
    f i^4 ≤ f (i+1)^2/8 := by
  have hh := Nat.pow_le_pow_left (hf.next i) 2
  rw [mul_pow,← pow_mul] at hh
  norm_num at hh
  omega

def build (hf : calendar f) (hd : ∀ n, sumRep D n ≤ 4) :
    (i : ℕ) → {E : Finset ℕ // stage D E (f i)}
  | 0 =>
    let h := extend hd hf.start (empty_subset _) (by simp [ways,solutions])
      (by intro N n; simp [mixed,ways,solutions,box])
    ⟨h.choose,h.choose_spec.2⟩
  | i+1 =>
    let E := build hf hd i
    let h := extend hd (hf.start.trans (hf.strict.monotone (Nat.zero_le (i+1))))
      (E.property.loc.trans (range_mono (hf.step i))) E.property.sidon E.property.cost
    ⟨h.choose,h.choose_spec.2⟩

lemma build_step (hf : calendar f) (hd : ∀ n, sumRep D n ≤ 4) (i : ℕ) :
    (build hf hd i).val ⊆ (build hf hd (i+1)).val := by
  let E := build hf hd i
  exact (extend hd (hf.start.trans (hf.strict.monotone (Nat.zero_le (i+1))))
    (E.property.loc.trans (range_mono (hf.step i))) E.property.sidon E.property.cost).choose_spec.1

theorem on_calendar (hf : calendar f) (hd : ∀ n, sumRep D n ≤ 4) :
    ∃ B : Set ℕ, (∀ n, sumRep B n ≤ 2) ∧ controlled D B ∧
      ∀ i, f i^2 ≤ 16*(box B (f i^4)).card := by
  let P (i) := (build hf hd i).val
  have hm : Monotone P := monotone_nat_of_le_succ (build_step hf hd)
  refine ⟨total P,total_cap hm (fun i => (build hf hd i).property.sidon),?_,?_⟩
  · intro N n
    obtain ⟨i,hi⟩ := catches hm (T := box (total P) N) (fun _ hx => (mem_box.mp hx).2)
    have hu : (box (total P) N : Set ℕ) ⊆ box (P i) N :=
      fun _ hx => mem_box.mpr ⟨(mem_box.mp hx).1,hi hx⟩
    refine le_trans (Nat.pow_le_pow_left (ways_mono Subset.rfl ?_ n) 4)
      ((build hf hd i).property.cost N n)
    exact fun _ hx => mem_box.mpr ⟨(mem_box.mp hx).1,hu (mem_box.mp hx).2⟩
  · intro i
    have hh := (build hf hd i).property
    exact hh.size.trans (Nat.mul_le_mul_left _ (card_le_card
      (fun x hx => mem_box.mpr ⟨mem_range.mp (hh.loc hx),i,hx⟩)))

end Erdos749.Trap.Fourth
