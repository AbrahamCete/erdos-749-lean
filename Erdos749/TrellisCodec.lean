import Erdos749.TrellisCombine

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open Function
variable {V W Ω : Type} [AddCommGroup V] [AddCommGroup W]
  {c m k : ℕ} {s : Finset V} {D E : Finset W} {t : V}

structure Codec (V W : Type) [AddCommGroup V] [AddCommGroup W] (c m : ℕ) where
  read : V → W
  write : W → V
  correct : LeftInverse read write
  menu : V → Finset W
  carry : ∀ a b, read a + read b ∈ menu (a+b)
  menu_le : ∀ t, (menu t).card ≤ m
  lift_le : ∀ (T : Finset V) (w : W), (cell T read w).card ≤ c

namespace Codec

variable (R : Codec V W c m)

def code (D : Finset W) := D.image R.write

@[simp] lemma code_card : (R.code D).card = D.card :=
  card_image_of_injective _ R.correct.injective

lemma mem_code {x : V} (h : x ∈ R.code D) : R.read x ∈ D := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  rwa [R.correct]

@[simp] lemma read_code : (R.code D).image R.read = D := by
  rw [code, image_image, R.correct.id, image_id]

lemma menu_pos (t : V) : (R.menu t).Nonempty :=
  ⟨_, by simpa using R.carry t 0⟩

lemma cover [Fintype W] (s : Finset V) (D : Finset W) (t : V) :
    mixed s (R.code D) t ≤ c * ∑ z ∈ R.menu t, mixed (s.image R.read) D z := by
  let T := meet s (R.code D) t
  let F x := R.read x + R.read (t-x)
  have he : T.card = ∑ z ∈ R.menu t, (cell T F z).card := by
    apply card_eq_sum_card_fiberwise
    exact fun x _ => by simpa [F] using R.carry x (t-x)
  rw [mixed, ← show T = meet s (R.code D) t from rfl, he, mul_sum]
  apply sum_le_sum
  intro z _
  rw [mul_comm]
  apply count_rows _ R.read
  · intro x hx
    obtain ⟨h, hF⟩ := mem_cell.mp hx
    obtain ⟨hs, hc⟩ := mem_meet.mp h
    apply mem_meet.mpr
    refine ⟨mem_image_of_mem _ hs, ?_⟩
    rw [← hF, show F x = _ from rfl, add_sub_cancel_left]
    exact R.mem_code hc
  · intro a _
    exact R.lift_le _ _

lemma bound [Fintype W] (h : Bound D E k) :
    Bound (R.code D) (R.code E) (c*m*k) := by
  intro t
  refine (R.cover _ _ _).trans ?_
  rw [read_code, mul_assoc]
  apply Nat.mul_le_mul_left
  refine le_trans ?_ (Nat.mul_le_mul_right _ (R.menu_le t))
  simpa using sum_le_sum (s := R.menu t) (fun z _ => h z)

lemma light [Fintype W] [Fintype Ω] {f : Ω → Finset W} {b u : ℝ} (hb : 0 < b)
    (hc : 0 < c) (h : ∀ z, Light (fun w => (mixed (s.image R.read) (f w) z : ℝ)) b u)
    (t : V) : Light (fun w => (mixed s (R.code (f w)) t : ℝ))
      ((c : ℝ)*m*b) ((c : ℝ)*m*u) := by
  apply Light.cover (R.menu t) (R.menu_pos t) (by exact_mod_cast hc) hb
    (by exact_mod_cast R.menu_le t) _ (fun z _ => h z)
  intro w
  exact ⟨by positivity, by exact_mod_cast R.cover s (f w) t⟩

end Codec

end Erdos749.Trellis
