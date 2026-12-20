import Erdos749.ApexCone

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Apex

variable {d s C z m n i j a b k t : ℕ} {D X Y T U W A B F G : V}

open Packets
variable {whole : Bool}

lemma Low.sub {f g : Script} (h : Low n a b f) (g' : Low n a b g) : Low n a b (f-g) := by
  simpa [sub_eq_add_neg] using h.add (g'.scale (-1))

def restrict (g : M) (X : V) : Script := fun _ H => g (X ∩ H)

lemma interpolated (g : M) (hx : X ⊆ range n) : Low n 0 X.card (restrict g X) := by
  induction X using Finset.induction_on generalizing g with
  | empty =>
    have he : restrict g ∅ = g ∅ • (1:Script) := by ext F H; simp [restrict]
    rw [he]
    exact (Low.one _ _ _).scale _
  | @insert i X hi ih =>
    obtain ⟨hv,hu⟩ := insert_subset_iff.mp hx
    let u : M := fun H => g (insert i H)
    have hh : restrict g (insert i X) =
        restrict g X + (restrict u X - restrict g X)*product ∅ {i} := by
      ext F H
      by_cases ht : i ∈ H
      · have he : insert i X ∩ H = insert i (X ∩ H) := by ext j; simp;grind
        simp [restrict,he,product,Marked.test,ht,u]
      have he : insert i X ∩ H = X ∩ H := by ext j; simp;grind
      simp [restrict,he,product,Marked.test,ht]
    rw [hh,card_insert_of_notMem hi]
    have hg : Low n 0 1 (product ∅ {i}) := Low.basic (empty_subset _)
      (singleton_subset_iff.mpr hv) (by simp) (by simp)
    exact ((ih g hu).mono le_rfl (Nat.le_succ _)).add (((ih u hu).sub (ih g hu)).mul hg)

theorem complete (h : ¬∃ F ⊆ range n, Bounds whole C n F ∧ Allowed k n (holes F n)) :
    Nonempty (Proof whole k C n 0 (bits n)) := by
  let g : M := fun H => if Allowed k n H then 0 else -1
  let f := restrict g (range n)
  have he : Low n 0 (2^bits n) f := (interpolated g (Subset.rfl : range n ⊆ range n)).mono
    (Nat.zero_le _) (by
      rw [card_range]
      exact (Nat.le_succ n).trans (Nat.lt_pow_succ_log_self (by decide : 1<2) (n+1)).le)
  refine ⟨⟨1,fun _ => f,fun _ => ∅,fun _ _ => he,by simp,?_,?_⟩⟩
  · intro _ _ F _ H hH _ _
    simp [f,restrict,inter_eq_right.mpr hH.1,g,hH]
  intro F hf hb
  have hh : ¬ Allowed k n (holes F n) := fun hu => h ⟨F,hf,hb,hu⟩
  have hg : holes F n ⊆ range n := sdiff_subset
  simp [actual,f,restrict,inter_eq_right.mpr hg,g,hh]

theorem obstruction_iff (k C n) : ¬FiniteTest.test k C n ↔
    Nonempty (Proof false k C n 0 (bits n)) := by
  constructor
  · intro h
    exact complete (mt (exact_test _ _ _).mpr h)
  rintro ⟨p⟩
  exact p.failed

/-- This hierarchy is complete for the exact anchored bridge, but a
single bounded level can never disprove the conjecture. -/
theorem negation_iff : ¬ erdos_749 ↔
    ∃ k > 0, ∀ C, ∃ n d s, Nonempty (Proof false k C n d s) := by
  rw [FiniteTest.negation_iff]
  constructor
  · rintro ⟨k,hk,h⟩
    refine ⟨k,hk,fun C => ?_⟩
    obtain ⟨n,hn⟩ := h C
    exact ⟨n,0,bits n,(obstruction_iff k C n).mp hn⟩
  rintro ⟨k,hk,h⟩
  refine ⟨k,hk,fun C => ?_⟩
  obtain ⟨n,_,_,⟨p⟩⟩ := h C
  exact ⟨n,p.failed⟩

theorem Proof.lower_bound (h : Proof whole k C n d s) :
    C < 1064*d + 21200*s + 42400*bits (d+s) + 365785 :=
  lt_of_not_ge fun hg => no_proof whole k n ((linear d s).trans hg) ⟨h⟩

end Erdos749.Moment.Apex
