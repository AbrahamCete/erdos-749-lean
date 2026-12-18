import Erdos749.AmpStep

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Amp

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {K t J : ℕ} {V : Finset ℕ} {f : ℕ → ℕ}

lemma empty_pool (K : ℕ) : pool K (fun _ => ∅) = ∅ := by ext; simp [pool]

lemma empty_safe (D : Set ℕ) (b K : ℕ) : safe D (fun _ => ∅) b K := by
  refine ⟨by simp [ways,solutions],by simp [empty_pool,ways,solutions],?_⟩
  intro N n
  simp [empty_pool,mixed,ways,solutions,box]

variable (hf : plan K f) (hd : ∀ n : ℕ, sumRep D n ≤ 4*b^2)

def build (hf : plan K f) (hd : ∀ n : ℕ, sumRep D n ≤ 4*b^2) :
    (i : ℕ) → {C : Ink → Finset ℕ // achieved D C b K (f i)}
  | 0 =>
    let h := warm hf.start (empty_safe D b K) (by simp [empty_pool]) hd
    ⟨h.choose,h.choose_spec.2⟩
  | i+1 =>
    let C := build hf hd i
    let h := warm (hf.start.trans (hf.original.strict.monotone (Nat.zero_le (i+1))))
      C.property.tosafe (C.property.loc.trans (range_mono (hf.step i))) hd
    ⟨h.choose,h.choose_spec.2⟩

lemma builds (j : Ink) : Monotone (fun i => (build hf hd i).val j) := by
  apply monotone_nat_of_le_succ
  intro i
  let C := build hf hd i
  exact (warm (hf.start.trans (hf.original.strict.monotone (Nat.zero_le (i+1))))
    C.property.tosafe (C.property.loc.trans (range_mono (hf.step i))) hd).choose_spec.1 j

def wave (i : ℕ) := pool K (build hf hd i).val

lemma waves : Monotone (wave hf hd) := by
  intro i j h x hx
  obtain ⟨a,ha,hu⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨a,ha,builds hf hd a h hu⟩

lemma colour_total : coloured (total (wave hf hd)) K := by
  refine ⟨fun j => total (fun i => (build hf hd i).val j),?_,?_⟩
  · intro j hj
    exact total_cap (builds hf hd j) (fun i => (build hf hd i).property.sidon j hj)
  · rintro x ⟨i,hi⟩
    obtain ⟨j,hj,hx⟩ := mem_biUnion.mp hi
    exact ⟨j,hj,i,hx⟩

lemma expense_total : expense D (total (wave hf hd)) b K := by
  intro N n
  let P := wave hf hd
  obtain ⟨i,hi⟩ := catches (waves hf hd) (T := box (total P) N) (fun _ hx => (mem_box.mp hx).2)
  have hu : (box (total P) N : Set ℕ) ⊆ box (P i) N :=
    fun _ hx => mem_box.mpr ⟨(mem_box.mp hx).1,hi hx⟩
  refine le_trans (Nat.pow_le_pow_left (ways_mono Subset.rfl ?_ n) 4)
    ((build hf hd i).property.cost N n)
  exact fun _ hx => mem_box.mpr ⟨(mem_box.mp hx).1,hu (mem_box.mp hx).2⟩

include hf hd in
theorem upper :
    ∃ B : Set ℕ, (∀ n, sumRep B n ≤ 64*K+40) ∧ coloured B K ∧ expense D B b K ∧
      ∀ i, 1-(1541:ℝ)/(K+6) ≤ (B+B).partialDensity Set.univ ((K+6)*f i^4) := by
  refine ⟨total (wave hf hd),total_cap (waves hf hd) (fun i => (build hf hd i).property.cap),
    colour_total hf hd, expense_total hf hd,?_⟩
  intro i
  have hh := hf.start.trans (hf.original.strict.monotone (Nat.zero_le i))
  have hp : 0 < f i^4 := pow_pos (by omega) _
  exact partial_of_holes (fun _ ha => ⟨i,ha⟩) hp (build hf hd i).property.miss

end Erdos749.Trap.Amp
