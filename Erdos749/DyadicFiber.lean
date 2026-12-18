import Erdos749.DyadicSpan

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Dyadic
open Erdos749.Cube

variable {I : Type} [Fintype I] {P : I → Finset ℕ}

/-!
A fixed power-of-two profile does not affect the uniqueness of
reconstruction in a nonempty proper pattern class.
-/

def BadAt (e : Four) (x : Choice P) (f : I → Pattern) : Prop :=
  clash (scaled e (entry x f))

variable {x y : Choice P} {e : Four} {f : I → Pattern} {g : Pattern}

lemma change_scaled (hp : Pools P) (h : ∀ i ∉ block f g, x i = y i) (e : Four) (j : Fin 4) :
    change g j ((mult x (block f g):ℚ)/mult y (block f g)) (scaled e (entry y f) j) =
    scaled e (entry x f) j := by
  simp only [scaled,Nat.cast_mul]
  rw [← change_row hp h j]
  unfold change
  split <;> ring

lemma unique_at (hp : Pools P) (h₁ : g.Nonempty) (h₂ : g ≠ univ)
    (hx : BadAt e x f) (hy : BadAt e y f) (h : ∀ i ∉ block f g, x i = y i) : x = y := by
  let L := block f g
  have he (j) : (0:ℚ) < scaled e (entry y f) j := by
    exact_mod_cast Nat.mul_pos (show 0 < 2^(e j) by positivity) (mult_pos hp y (row f j))
  have hh : (mult x L:ℚ)/mult y L = 1 := by
    refine Cube.balance (g := g) h₁ h₂ (he 0) (he 1) (he 2) (he 3) ?_ ?_ ?_ ?_
    · exact_mod_cast hy.1
    · exact_mod_cast hy.2.1
    · exact_mod_cast hy.2.2
    · simp only [L,change_scaled hp h]
      exact_mod_cast hx.1
  have ht := (div_eq_one_iff_eq (by exact_mod_cast (mult_pos hp y L).ne' :
    (mult y L:ℚ) ≠ 0)).mp hh
  have hs : mult x L = mult y L := by exact_mod_cast ht
  funext i
  exact if hi : i ∈ L then mult_identity hp hs i hi else h i hi

lemma active_at (h : BadAt e x f) : ∃ i, f i ≠ ∅ := by
  by_contra! hne
  have hu : entry x f = fun _ => 1 := by funext j; simp [entry,row,hne,mult]
  unfold BadAt at h
  exact no_pure e (hu ▸ h)

def slice (P : I → Finset ℕ) (f : I → Pattern) (e : Four) :=
  univ.filter (fun x : Choice P => BadAt e x f ∧ ∀ i, f i ≠ univ)

theorem slice_bound {w : I → ℕ} (hp : Pools P) (hw : ∀ i, 1 < w i)
    (hP : ∀ i, w i ^ 144 ≤ (P i).card) (f : I → Pattern) (e : Four) :
    (slice P f e).card * (loss w f)^9 ≤ Fintype.card (Choice P) := by
  by_cases hn : (slice P f e).Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨hb,hh⟩ := (mem_filter.mp hx).2
    obtain ⟨g,hg,hg',he⟩ := active_gain hw hh (active_at hb)
    have h₁ : (loss w f)^9 ≤ ∏ i ∈ block f g, (P i).card := by
      refine (Nat.pow_le_pow_left he _).trans ?_
      unfold share
      rw [← pow_mul,show 16*9 = (144:ℕ) by decide,← prod_pow]
      apply Finset.prod_le_prod
      intro i hi
      have ht : f i ≠ ∅ := (mem_filter.mp hi).2 ▸ hg.ne_empty
      rw [Cube.penalty,ite_eq_right ht]
      exact hP i
    refine (Nat.mul_le_mul_left _ h₁).trans (fiber_bound _ _ ?_)
    exact fun _ ha _ hb => unique_at hp hg hg' (mem_filter.mp ha).2.1 (mem_filter.mp hb).2.1
  · simp [not_nonempty_iff_eq_empty.mp hn]

end Erdos749.Dyadic
