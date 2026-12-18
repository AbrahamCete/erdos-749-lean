import Erdos749.TrapMerge

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

/-!
Finite requirements persist through any increasing union. For the
cap it is enough to catch an entire finite prefix at some stage.
-/

def total (P : ℕ → Finset ℕ) := {x | ∃ i, x ∈ P i}

variable {P : ℕ → Finset ℕ}

lemma catches (hp : Monotone P) (h : ∀ x ∈ T, x ∈ total P) :
    ∃ i, T ⊆ P i := by
  have hh : ∀ᶠ i in atTop, ∀ x ∈ T, x ∈ P i := by
    refine (T.eventually_all).mpr ?_
    intro x hx
    obtain ⟨i,hi⟩ := h x hx
    exact (eventually_ge_atTop i).mono fun _ hj => hp hj hi
  obtain ⟨i,hi⟩ := hh.exists
  exact ⟨i,fun _ h => hi _ h⟩

lemma total_cap (hp : Monotone P) (hc : ∀ i n, ways (P i) (P i) n ≤ c) (n : ℕ) :
    sumRep (total P) n ≤ c := by
  obtain ⟨i,hi⟩ := catches hp (T := box (total P) (n+1)) (fun _ hx => (mem_box.mp hx).2)
  rw [← self]
  exact (ways_mono hi hi n).trans (hc i n)

lemma total_oriented (hp : Monotone P) (ho : ∀ i, oriented R (P i)) :
    oriented R (total P) := by
  rintro x ⟨i,hi⟩ y ⟨j,hj⟩ z ⟨k,hk⟩
  exact ho (i+j+k) _ (hp (by omega : i ≤ i+j+k) hi)
    _ (hp (by omega : j ≤ i+j+k) hj) _ (hp (by omega : k ≤ i+j+k) hk)

def complete (R : ℕ → Prop) (D : Set ℕ) := ∀ T, pattern R T → hosts D T

lemma init (R : ℕ → Prop) (c : ℕ) : Prepared R c ∅ :=
  ⟨by simp [oriented],by simp [ways,solutions]⟩

def stack (hr : room R) : ℕ → {F // Prepared R 4 F}
  | 0 => ⟨∅,init _ _⟩
  | i+1 =>
    let h := Prepared.batch hr le_rfl (stack hr i).property (range i).powerset
    ⟨h.choose,h.choose_spec.2.1⟩

def pieces (hr : room R) (i : ℕ) := (stack hr i).val

lemma pieces_step (hr : room R) (i : ℕ) :
    pieces hr i ⊆ pieces hr (i+1) ∧
      ∀ T ⊆ range i, pattern R T → hosts (pieces hr (i+1)) T := by
  have h := (Prepared.batch hr le_rfl (stack hr i).property (range i).powerset).choose_spec
  exact ⟨h.1,fun T ht => h.2.2 T (mem_powerset.mpr ht)⟩

theorem host (hr : room R) :
    ∃ D : Set ℕ, (∀ n, sumRep D n ≤ 4) ∧ oriented R D ∧ complete R D := by
  have hm := monotone_nat_of_le_succ (fun i => (pieces_step hr i).1)
  refine ⟨total (pieces hr),total_cap hm (fun i => (stack hr i).property.cap),
    total_oriented hm (fun i => (stack hr i).property.orient),?_⟩
  intro T ht
  obtain ⟨i,hi⟩ := bound T
  have hh := (pieces_step hr i).2 T (fun x hx => mem_range.mpr (hi x hx)) ht
  exact hh.mono fun _ hx => ⟨i+1,hx⟩

def avoids (R : ℕ → Prop) (k : ℕ) (F : Finset ℕ) :=
  ∀ T ⊆ F, pattern R T → T.card ≤ k

lemma complete.avoids (h : complete R D) (hc : compatible D B k) (hf : ∀ x ∈ F, x ∈ B) :
    avoids R k F := by
  intro T ht hh
  obtain ⟨n,hn⟩ := h T hh
  exact hc.test (fun _ hx => hf _ (ht hx)) hn

lemma oriented.companion (h : oriented R D) (hc : ∀ x ∈ B, ∀ y ∈ B, x < y → ¬R (y-x))
    (hf : ∀ T : Finset ℕ, (∀ x ∈ T, x ∈ B) → falling T → T.card ≤ k) :
    compatible D B k := by
  apply compatible.of_test
  intro T n ht hn
  refine hf _ ht ?_
  intro x hx y hy z hz hxy hyz
  obtain ⟨_,h₁⟩ := hn x hx
  obtain ⟨_,h₂⟩ := hn y hy
  obtain ⟨_,h₃⟩ := hn z hz
  have hv := h _ h₃ _ h₂ _ h₁ (by omega) (by omega)
    (by rw [show n-x-(n-z)=z-x by omega]; exact hc _ (ht _ hx) _ (ht _ hz) (by omega))
  omega

end Erdos749.Trap
