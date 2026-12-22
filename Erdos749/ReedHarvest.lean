import Erdos749.ReedFactor
import Erdos749.ReedSwitch

/-!
Select low labels for coverage. A surjective additive projection can
simultaneously be required to give separated slopes at a new place.
-/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed
open scoped BigOperators

variable {R : Type*} [CommRing R] [Fintype R] {s t : ℕ}

def join (u : Input s R) := Fin.append u.1 u.2

omit [CommRing R] [Fintype R] in
lemma join_surj : Function.Surjective (join (R:=R) (s:=s)) := by
  intro f
  exact ⟨(fun i => f (Fin.castAdd s i),fun i => f (Fin.natAdd s i)),
    Fin.append_castAdd_natAdd⟩

omit [Fintype R] in
lemma join_add (u v : Input s R) : join (u+v) = join u + join v := by
  funext i
  cases i using Fin.addCases <;>
    simp only [join, Fin.append_left, Fin.append_right, Pi.add_apply, Prod.fst_add, Prod.snd_add]

variable {K : Type*} [Field K] [Fintype K]

lemma transfer (π : R →+ K) (hp : Function.Surjective π) :
    Evenly (fun u : Input s R => π ∘ join u) := by
  refine evenly_of_turns fun f => ?_
  choose g hg using fun i => hp (f i)
  obtain ⟨v,hv⟩ := join_surj (s:=s) g
  refine ⟨Equiv.addRight v,fun u => ?_⟩
  ext i
  simp [join_add,hv,hg]

def lit (G : Finset R) (u : Fin t → R) (x : R) :=
  ∃ i ∈ tags t, ∃ j ∈ tags t, x * tag u i * tag u j ∈ G

def dark (G : Finset R) (u : Fin t → R) := (invertible R).filter fun x => ¬lit G u x

omit [Fintype R] in
lemma lit_join {ij : Label s × Label s} {G : Finset R} {x : R} {u : Input s R}
    (hi : ij ∈ tags s ×ˢ tags s) (h : x * tag u.1 ij.1 * tag u.2 ij.2 ∈ G) :
    lit G (join u) x := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hi
  refine ⟨ij.1.map (Fin.castAddEmb s),mem_tags.mpr ((mem_tags.mp h₁).map),
    ij.2.map (Fin.natAddEmb s),mem_tags.mpr ((mem_tags.mp h₂).map),?_⟩
  simpa only [tag,join,sum_map,Fin.natAddEmb_apply,Fin.castAddEmb_apply,
    Fin.append_left,Fin.append_right] using h

def trialsMean (s : ℕ) (G : Finset R) :=
  (↑(#(tags s ×ˢ tags s)) : ℝ) * proportion G

def missRate (s : ℕ) (G : Finset R) : ℝ :=
  1 / trialsMean s G + 2 * (1 - proportion (invertible R))

variable {G : Finset R}

lemma loss (hG : G ⊆ invertible R) (hs : 0 < trialsMean s G) {x : R} (hx : IsUnit x) :
    (𝔼 u : Input s R, if ¬lit G (join u) x then (1:ℝ) else 0) ≤ missRate s G := by
  convert (joint_hits s hG hx).spread hs (fun u => ¬lit G (join u) x) ?_ using 1
  · congr!
  · rfl
  intro u hu
  refine sum_eq_zero fun ij hi => ?_
  unfold prize flag
  exact ite_eq_right (fun h => hu (lit_join hi h))

lemma harvest (hG : G ⊆ invertible R) (hs : 0 < trialsMean s G) :
    (𝔼 u : Input s R, (#(dark G (join u)) : ℝ)) ≤ #(invertible R) * missRate s G := by
  simp only [dark,← sum_boole,expect_sum_comm]
  rw [← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun _ hx => loss hG hs (mem_invertible.mp hx)

lemma unit_pop (R : Type*) [CommRing R] [Fintype R] : (0:ℝ) < #(invertible R) := by
  exact_mod_cast card_pos.mpr (show (invertible R).Nonempty from ⟨1,by simp⟩)

theorem bright (hG : G ⊆ invertible R) (hs : 0 < trialsMean s G) :
    ∃ a : Fin (s+s) → R, (#(dark G a) : ℝ) ≤ #(invertible R) * missRate s G := by
  obtain ⟨u,hu⟩ := pick fun u : Input s R => (#(dark G (join u)) : ℝ)
  exact ⟨join u,hu.trans (harvest hG hs)⟩

theorem bright_spaced {h w : ℕ} (H : Place K h)
    (hq : Fintype.card K = 2^h) (ht : 2*(s+s)+6 ≤ h) (hw : w+w ≤ h)
    (π : R →+ K) (hp : Function.Surjective π)
    (hG : G ⊆ invertible R) (hs : 0 < trialsMean s G) {ε : ℝ}
    (he : 0 < ε) (hr : missRate s G ≤ ε / 2) :
    ∃ b : Fin (s+s) → R, (#(dark G b) : ℝ) < #(invertible R) * ε ∧
      Spaced H w (s+s+3) (tags (s+s)) (fun j => (tag (π ∘ b) j)⁻¹) := by
  let fee (v : Fin (s+s) → K) := fault (tags (s+s)) (ratios H (w-(s+s+3))) (tag v)
  let n : ℝ := #(invertible R) * ε
  have hn : 0 < n := mul_pos (unit_pop _) he
  let bill (u : Input s R) := (#(dark G (join u)) : ℝ) / n + fee (π ∘ join u)
  have hc : (𝔼 u, bill u) < 1 := by
    unfold bill
    rw [expect_add_distrib,← expect_div,transfer π hp fee]
    have hh := harvest hG hs
    have hh' : (𝔼 u : Input s R, (#(dark G (join u)) : ℝ)) / n ≤ 1 / 2 := by
      rw [div_le_iff₀ hn]
      exact hh.trans ((mul_le_mul_of_nonneg_left hr (unit_pop _).le).trans (le_of_eq
        (by unfold n; ring)))
    have hh'' : (𝔼 v, fee v) ≤ 1 / 8 := low_fault H hq ht hw
    linarith
  obtain ⟨u,hu⟩ := pick bill
  have he' : (#(dark G (join u)) : ℝ) / n + fee (π ∘ join u) < 1 := hu.trans_lt hc
  have hf : 0 ≤ fee (π ∘ join u) := fault_nn _ _ _
  have hx : 0 ≤ (#(dark G (join u)) : ℝ) / n := by positivity
  refine ⟨join u,(div_lt_one hn).mp (by linarith),space_of_fee H ?_⟩
  exact (show fee (π ∘ join u) < 1 by linarith)

end Erdos749.Reed
