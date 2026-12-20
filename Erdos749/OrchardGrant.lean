import Erdos749.OrchardEnsemble

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t : Tape p}
variable {τ σ : Tape p → Tape p}
variable {V : Finset (Tape p)}
variable {U : Finset (Stage c)}

abbrev Route (c : Size) (p : ℕ) := Stage c → Tape p → Tape p
def routes (U : Finset (Stage c)) (p : ℕ) [Fact p.Prime] := crew U (fun S => S.shifts p)

def older (U : Finset (Stage c)) (S : Stage c) := U.filter fun T => Far T S

lemma older_size (U : Finset (Stage c)) (S : Stage c) : (older U S).card ≤ S.n := by
  have hh : (older U S).image Stage.n ⊆ range S.n := by
    intro i hi
    obtain ⟨T, ht, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (mem_filter.mp ht).2.lt
  rw [← card_image_of_injective (older U S) (show Function.Injective Stage.n from
    fun _ _ h => Stage.unique h)]
  exact (card_le_card hh).trans (card_range _).le

def alarms (U : Finset (Stage c)) (g : ℕ → ZMod p) (S : Stage c) :=
  (older U S).biUnion fun T =>
    spoiled U (fun S => S.shifts p) T S (Far.blocked T S g)

lemma alarms_size (hc : Curve c.D g) (hp : 16 ≤ p) (hu : S ∈ U)
    (hs : Far.onset c ≤ S.n) :
    (alarms U g S).card * 2 ^ (S.n + 2) ≤ (routes U p).card := by
  have hr (S : Stage c) : (S.shifts p).Nonempty := card_pos.mp (S.shifts_pos _)
  have he : (alarms U g S).card * p ^ S.n ≤ (older U S).card * (routes U p).card := by
    apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
    rw [Finset.sum_mul]
    apply le_trans _ (le_of_eq (smul_eq_mul _ _))
    apply sum_le_card_nsmul
    intro T ht
    obtain ⟨ht, ht'⟩ := mem_filter.mp ht
    exact resample ht hu (fun e => ht'.lt.ne (congrArg Stage.n e)) hr
      (ht'.rare hc (by omega) hs)
  have hpow : 2 ^ (S.n + 2) * (older U S).card ≤ p ^ S.n := by
    calc
      _ ≤ _ := Nat.mul_le_mul_left _ ((older_size U S).trans Nat.lt_two_pow_self.le)
      _ = 2 ^ (S.n + 2 + S.n) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (4 * S.n) := Nat.pow_le_pow_right (by decide)
        (by have := S.np; omega)
      _ ≤ _ := by rw [pow_mul]; exact Nat.pow_le_pow_left hp _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (show 0 < p by omega) S.n)
  calc
    _ = (alarms U g S).card * p ^ S.n * 2 ^ (S.n + 2) := by rw [mul_right_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ he
    _ = (routes U p).card * (2 ^ (S.n + 2) * (older U S).card) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ hpow

structure Granted (U : Finset (Stage c)) (g : ℕ → ZMod p) (f : Route c p) : Prop where
  live : ∀ S ∈ U, f S ∈ S.shifts p
  clear : ∀ T ∈ U, ∀ S ∈ U, Far T S → (f T, f S) ∉ Far.blocked T S g

theorem grant (hc : Curve c.D g) (hp : 16 ≤ p) (hu : ∀ S ∈ U, Far.onset c ≤ S.n) :
    ∃ f, Granted U g f := by
  have he := geometric (k := 0) (f := Stage.n)
    (show Function.Injective (Stage.n (c := c)) from fun _ _ h => Stage.unique h)
    (B := alarms U g) (U := U) (fun _ _ => Nat.zero_le _)
    (fun S hs => alarms_size hc hp hs (hu S hs))
  have hr : 0 < (routes U p).card := card_pos.mpr
    (crew_nonempty _ (fun S => card_pos.mp (S.shifts_pos p)))
  have ht : ¬ routes U p ⊆ U.biUnion (alarms U g) :=
    fun h => by have := card_le_card h; omega
  obtain ⟨f, hf, hh⟩ := not_subset.mp ht
  refine ⟨f, (in_crew.mp hf).1, ?_⟩
  intro T ht S hs h h'
  exact hh (mem_biUnion.mpr ⟨S, hs, mem_biUnion.mpr
    ⟨T, mem_filter.mpr ⟨ht, h⟩, mem_filter.mpr ⟨hf, h'⟩⟩⟩)

end Erdos749.Orchard
