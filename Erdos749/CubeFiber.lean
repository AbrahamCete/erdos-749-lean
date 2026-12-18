import Erdos749.CubeRows

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Cube

variable {I : Type} [Fintype I] {P : I → Finset ℕ}

/-!
A forbidden four-term collision determines all the choices in a
nonempty proper pattern class, given the choices outside it.
-/

variable {x y : Choice P} {G : Finset I} {f : I → Pattern} {g : Pattern}

lemma bad_unique (hp : Pools P) (h₁ : g.Nonempty) (h₂ : g ≠ univ)
    (hx : Bad x f) (hy : Bad y f) (h : ∀ i ∉ block f g, x i = y i) : x = y := by
  let L := block f g
  have he (j) : (0:ℚ) < entry y f j := by exact_mod_cast mult_pos hp y (row f j)
  have hh : (mult x L:ℚ)/mult y L = 1 := by
    refine balance (g := g) h₁ h₂ (he 0) (he 1) (he 2) (he 3) ?_ ?_ ?_ ?_
    · exact_mod_cast hy.1
    · exact_mod_cast hy.2.1
    · exact_mod_cast hy.2.2
    · simp only [L,change_row hp h]
      exact_mod_cast hx.1
  have ht := (div_eq_one_iff_eq (by exact_mod_cast (mult_pos hp y L).ne' :
    (mult y L:ℚ) ≠ 0)).mp hh
  have hs : mult x L = mult y L := by exact_mod_cast ht
  funext i
  exact if hi : i ∈ L then mult_identity hp hs i hi else h i hi

abbrev Local (P : I → Finset ℕ) (G : Finset I) := (i : ↥G) → ↥(P i.val)

def overwrite (G : Finset I) (x : Choice P) (z : Local P G) : Choice P :=
  fun i => if hi : i ∈ G then z ⟨i,hi⟩ else x i

def forbidden (P : I → Finset ℕ) (f : I → Pattern) :=
  univ.filter (fun x : Choice P => Bad x f ∧ ∀ i, f i ≠ univ)

lemma fiber_bound (F : Finset (Choice P)) (L : Finset I)
    (hu : ∀ a ∈ F, ∀ b ∈ F, (∀ i ∉ L, a i = b i) → a = b) :
    F.card * (∏ i ∈ L, (P i).card) ≤ Fintype.card (Choice P) := by
  let T := (↥F) × Local P L
  let φ : T → Choice P := fun t => overwrite L t.1.val t.2
  have hinj : Function.Injective φ := by
    intro u v he
    have eq (i : I) := congrFun he i
    refine Prod.ext (Subtype.ext (hu _ u.1.property _ v.1.property ?_)) ?_
    · intro i hi
      simpa only [φ,overwrite,hi,dite_false] using eq i
    · funext i
      simpa [φ,overwrite,i.property] using eq i.val
  have he : Fintype.card (Local P L) = ∏ i ∈ L, (P i).card := by
    rw [Fintype.card_pi]
    simp only [Fintype.card_coe]
    exact prod_attach L (fun i => (P i).card)
  have hh := Fintype.card_le_of_injective φ hinj
  unfold T at hh
  rwa [Fintype.card_prod,Fintype.card_coe,he] at hh

lemma bad_fiber (hp : Pools P) (f : I → Pattern) (h₁ : g.Nonempty) (h₂ : g ≠ univ) :
    (forbidden P f).card * (∏ i ∈ block f g, (P i).card) ≤ Fintype.card (Choice P) := by
  exact fiber_bound _ _ fun _ hx _ hy =>
    bad_unique hp h₁ h₂ (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.1

end Erdos749.Cube
