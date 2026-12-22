import Erdos749.CoralRank

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

variable {a b d h i j k l m n p r s t u v w D M N : ℕ}

open Orchard

lemma late : W ≤ (atTop : Filter ℕ) := by
  rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite

lemma lift_eq {x y : ℕ → F} : lift x = lift y ↔ ∀ᶠ i in W, x i = y i := Germ.coe_eq

lemma lift_ne {x y : ℕ → F} : lift x ≠ lift y ↔ ∀ᶠ i in W, x i ≠ y i := by
  rw [Ne, lift_eq]
  rw [← Ultrafilter.frequently_iff_eventually]; simp

lemma repr (x : S) : ∃ f : ℕ → F, lift f = x :=
  Germ.inductionOn x (p := fun x => ∃ f : ℕ → F, lift f = x) fun f => ⟨f,rfl⟩

/-- Countable traces on the ultraproduct force an actual uniform bound. -/
theorem handle {X : ℕ → Finset F} {Y : Set S} (hy : Y.Countable)
    (hx : ∀ f : ℕ → F, (∀ᶠ i in W, f i ∈ X i) → lift f ∈ Y) :
    ∃ B : ℕ, ∀ᶠ i in W, (X i).card ≤ B := by
  by_contra! h
  have large (N : ℕ) : ∀ᶠ i in W, N < (X i).card :=
    Ultrafilter.frequently_iff_eventually.mp (by simpa using h N)
  obtain ⟨y,hy'⟩ := (hy.insert 0).exists_eq_range ⟨0,Set.mem_insert _ _⟩
  choose v hv using fun n => repr (y n)
  have ex (i : ℕ) : ∃ x : F, 0 < (X i).card →
      x ∈ X i ∧ x ∉ (range ((X i).card-1)).image (fun j => v j i) := by
    by_cases h : 0 < (X i).card
    · obtain ⟨x,hx,hx'⟩ := exists_mem_notMem_of_card_lt_card
        (show #((range ((X i).card-1)).image (fun j => v j i)) < (X i).card by
          apply card_image_le.trans_lt
          rw [card_range]; omega)
      exact ⟨x, fun _ => ⟨hx,hx'⟩⟩
    · exact ⟨0,fun h' => (h h').elim⟩
  choose z hz using ex
  have hz' : lift z ∈ insert (0:S) Y :=
    Set.mem_insert_of_mem _ (hx z ((large 0).mono fun i hi => (hz i hi).1))
  rw [hy'] at hz'
  obtain ⟨j,hj⟩ := hz'
  have he := lift_eq.mp ((hv j).trans hj)
  obtain ⟨i,hi,hi'⟩ := ((large (j+1)).and he).exists
  exact (hz i (by omega)).2 (mem_image.mpr ⟨j,mem_range.mpr (by omega),hi'⟩)

structure Pace where
  step : ℕ → ℕ
  high : ∀ i, i < step i

namespace Pace

variable (q : Pace)

lemma pos (i : ℕ) : 0 < q.step i := (Nat.zero_le i).trans_lt (q.high i)

def shift (j : ℕ) (x : S) : S :=
  Quotient.lift (fun f : ℕ → F => lift (fun i => orbit 3 (q.step i * j) (f i)))
    (fun f g h => lift_eq.mpr ((show f =ᶠ[W] g from h).mono
      fun i hi => congrArg (orbit 3 (q.step i * j)) hi)) x

lemma shift_lift (j : ℕ) (x : ℕ → F) :
    q.shift j (lift x) = lift (fun i => orbit 3 (q.step i * j) (x i)) := rfl

def turn (j : ℕ) : S →+* S where
  toFun := q.shift j
  map_zero' := by
    change q.shift j (lift 0) = lift 0
    rw [shift_lift]; congr 1; funext; simp
  map_one' := by
    change q.shift j (lift 1) = lift 1
    rw [shift_lift]; congr 1; funext; simp
  map_add' x y := by
    obtain ⟨f,rfl⟩ := repr x; obtain ⟨g,rfl⟩ := repr y
    rw [← map_add, shift_lift, shift_lift, shift_lift, ← map_add]
    congr 1; funext; simp
  map_mul' x y := by
    obtain ⟨f,rfl⟩ := repr x; obtain ⟨g,rfl⟩ := repr y
    rw [← map_mul, shift_lift, shift_lift, shift_lift, ← map_mul]
    congr 1; funext; simp

lemma turn_lift (j : ℕ) (x : ℕ → F) :
    q.turn j (lift x) = lift (fun i => orbit 3 (q.step i * j) (x i)) := rfl

lemma turn_zero (x : S) : q.turn 0 x = x := by
  obtain ⟨f,rfl⟩ := repr x
  rw [turn_lift]; congr 1; funext; simp [orbit]

lemma turn_add (i j : ℕ) (x : S) : q.turn (i+j) x = q.turn i (q.turn j x) := by
  obtain ⟨f,rfl⟩ := repr x
  simp only [turn_lift,mul_add,orbit,iterateFrobenius_add_apply]

def field (d : ℕ) : Subfield S := (q.turn d).eqLocusField (RingHom.id S)

lemma mem {x : S} : x ∈ q.field d ↔ q.turn d x = x := Iff.rfl

lemma fixed {x : ℕ → F} :
    lift x ∈ q.field d ↔ ∀ᶠ i in W, x i ∈ cell 3 (q.step i*d) :=
  lift_eq (x := fun i => orbit 3 (q.step i*d) (x i)) (y := x)

lemma static {x : S} (hx : x ∈ q.field 1) (j : ℕ) : q.turn j x = x := by
  induction j with
  | zero => exact q.turn_zero x
  | succ j ih => rw [turn_add,q.mem.mp hx,ih]

lemma rich : ¬ (↑(q.field 1) : Set S).Countable := by
  intro hc
  have hs (i : ℕ) : ∃ X : Finset F, i < X.card ∧ ∀ x ∈ X, x ∈ cell 3 (q.step i*1) := by
    rw [Nat.mul_one]
    obtain ⟨hf,hh⟩ := cell_size 3 (q.pos i)
    let := Fintype.ofFinite (cell 3 (q.step i))
    refine ⟨univ.image (Subtype.val : cell 3 (q.step i) → F), ?_, ?_⟩
    · rw [card_image_of_injective _ Subtype.val_injective, card_univ,
        ← Nat.card_eq_fintype_card,hh]
      exact (q.high i).trans (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide : 2 ≤ 3) _))
    · intro x hx; obtain ⟨x,-,rfl⟩ := mem_image.mp hx
      exact x.property
  choose X hx hb using hs
  obtain ⟨B,hB⟩ := handle (X := X) hc
    (fun f hh => q.fixed.mpr (hh.mono fun i hi => hb i _ hi))
  obtain ⟨i,hi,he⟩ := (hB.and ((eventually_gt_atTop B).filter_mono late)).exists
  exact he.not_ge ((hx i).le.trans hi)

end Pace

end Erdos749.Coral
