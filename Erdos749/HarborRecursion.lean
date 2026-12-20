import Erdos749.HarborThin

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators Pointwise
open Function
variable {n l m x y t : ℕ} {S T : Finset (Word n)}
variable {F : State} {η : ℝ}

section
variable {α : ℕ → Type} [∀ i, Nonempty (α i)]

def extend (n : ℕ) (u : ∀ i, i < n → α i) (i : ℕ) : α i :=
  if h : i < n then u i h else Classical.arbitrary _

theorem serial (R : (n : ℕ) → (∀ i, α i) → α n → Prop)
    (det : ∀ n f g, (∀ i < n, f i = g i) → ∀ x, R n f x → R n g x)
    (step : ∀ n f, (∀ i < n, R i f (f i)) → ∃ x, R n f x) :
    ∃ f, ∀ n, R n f (f n) := by
  let next (n : ℕ) (u : ∀ i, i < n → α i) :=
    if h : ∀ i < n, R i (extend n u) (extend n u i)
    then (step n (extend n u) h).choose else Classical.arbitrary _
  let f := Nat.strongRec (motive := α) next
  refine ⟨f, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let g := extend n (fun i _ => f i)
    have he : ∀ i < n, f i = g i := by
      intro i hi
      simp [g, extend,hi]
    have hr : ∀ i < n, R i g (g i) := by
      intro i hi
      rw [← he i hi]
      exact det i f g (fun j hj => he j (hj.trans hi)) _ (ih _ hi)
    apply det n g f (fun i hi => (he i hi).symm)
    have hf : f n = (step n g hr).choose := by
      change Nat.strongRec (motive := α) next n = _
      rw [Nat.strongRec_eq]
      exact dite_eq_left hr
    rw [hf]
    exact (step n g hr).choose_spec
end

lemma history_congr (F G : State) (h : ∀ i < n, F i = G i) : history F n = history G n := by
  unfold history before
  exact congrArg (Finset.image _) (Finset.biUnion_congr rfl
    (fun i hi => by rw [h i (mem_range.mp hi)]))

end Erdos749.Harbor
