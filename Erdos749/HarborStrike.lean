import Erdos749.HarborPhase

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators
open Function
variable {G : Type} [AddCommGroup G] {s t : Finset G} {x y z : G} {C k v : ℕ}

variable [Fintype G]

abbrev Tags (k : ℕ) := Bool × Fin k
abbrev Match (k : ℕ) := Fin k × Fin k
abbrev Phase (G : Type) (k : ℕ) := Tags k → G
abbrev Family (G : Type) (k : ℕ) := Tags k → Finset G

def a (p : Match k) : Tags k := (false,p.1)
def b (p : Match k) : Tags k := (true,p.2)

def score (D : Family G k) (z : G) (p : Match k) (u : Phase G k) : ℝ :=
  mixed (D (a p)) (D (b p)) (z-(u (a p) + u (b p)))

def index (i : Tags k) (x : G) : Phase G k := fun j => if i = j then x else 0

def mass (G : Type) [Fintype G] (v : ℕ) : ℝ := (v : ℝ)*v/Fintype.card G

lemma pin {i : Tags k} {p : Match k} (hi : i = a p ∨ i = b p)
    (u : Phase G k) (z : G) (D : Family G k)
    (hD : ∀ j, (D j).card = v) :
    (𝔼 x : G, score D z p (u + index i x)) = mass G v := by
  let t := z-(u (a p) + u (b p))
  trans 𝔼 r, (mixed (D (a p)) (D (b p)) r : ℝ)
  · apply Fintype.expect_equiv (Equiv.subLeft t)
    intro x
    unfold score
    have hh : a p ≠ b p := by simp [a,b]
    have he : z-((u + index i x) (a p) + (u + index i x) (b p)) = t-x := by
      rcases hi with rfl|rfl <;> simp [index, hh, Ne.symm hh, t] <;> abel
    rw [he]
    rfl
  · rw [mixed_avg, hD, hD]
    rfl

lemma smear {V : Type} [AddCommGroup V] [Fintype V] (f g : V → ℝ)
    (r : G → V) {c : ℝ} (hf : ∀ u, (𝔼 x, f (u+r x)) = c)
    (hg : ∀ u x, g (u+r x) = g u) :
    (𝔼 u, f u * g u) = c * 𝔼 u, g u := by
  calc
    _ = 𝔼 x, 𝔼 u, f (u+r x) * g (u+r x) := by
      conv_lhs => rw [← Fintype.expect_const (ι := G) (𝔼 u, f u * g u)]
      apply congrArg (Finset.expect univ)
      ext x
      exact (Fintype.expect_equiv (Equiv.addRight (r x)) _ _ (fun _ => rfl)).symm
    _ = _ := by
      rw [avg_comm, Finset.mul_expect]
      simp only [hg, ← Finset.expect_mul, hf]

lemma score_avg (D : Family G k) (hD : ∀ j, (D j).card = v) (z : G) (p : Match k) :
    (𝔼 u, score D z p u) = mass G v := by
  simpa using smear (score D z p) (fun _ => 1) (index (a p)) (fun u =>
    pin (Or.inl rfl) u z D hD) (fun _ _ => rfl)

lemma private_index {p q : Match k} (h : p ≠ q) :
    ∃ i, (i = a p ∨ i = b p) ∧ i ≠ a q ∧ i ≠ b q := by
  by_cases hf : p.1 = q.1
  · have hs : p.2 ≠ q.2 := fun hh => h (Prod.ext hf hh)
    exact ⟨b p, Or.inr rfl, by simp [a,b], by simpa [b]⟩
  · exact ⟨a p, Or.inl rfl, by simpa [a], by simp [a,b]⟩

lemma cross (D : Family G k) (hD : ∀ j, (D j).card = v) (z : G)
    {p q : Match k} (h : p ≠ q) :
    (𝔼 u, score D z p u * score D z q u) = mass G v ^ 2 := by
  obtain ⟨i,hi,ha,hb⟩ := private_index h
  have he := smear (score D z p) (score D z q) (index i)
    (fun u => pin hi u z D hD) (fun u x => by simp [score,index,ha,hb])
  rw [he, score_avg D hD, sq]

end Erdos749.Harbor
