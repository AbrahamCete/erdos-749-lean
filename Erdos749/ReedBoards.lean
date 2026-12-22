import Erdos749.ReedSelect
import Erdos749.ReedArray
import Erdos749.ReedDirection

/-! Apply one high selector to the two catalogues. Changes in the older
low target generate at most a bilinear array of high field elements. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

open Draw

variable {K : Type*} [Field K] [Fintype K] {s t m h k d e r b : ℕ}
    (H : Place K h) {f : Word}

def scores (H : Place K h) (f : Word) (m : ℕ)
    (data : Code K s s) (i j : Label s) :=
  data.2 * offset H f m (decode data.1 i j)

def matrices (H : Place K h) (f : Word) (m s : ℕ) :=
  univ.image (scores (s:=s) H f m)

theorem card_matrices (f : Word) (m s : ℕ) :
    #(matrices H f m s) ≤ Fintype.card K ^ (s*s+1) := by
  refine card_image_le.trans ?_
  simp [Code,pow_succ]

variable {A : Finset (Label s)} {B : Finset (Label t)} {turn : Label t → K}

structure Spaced (H : Place K h) (w r : ℕ) (B : Finset (Label t))
    (turn : Label t → K) : Prop where
  nz : ∀ j ∈ B, turn j ≠ 0
  gap : ∀ i ∈ B, ∀ j ∈ B, i ≠ j → turn j / turn i ∉ ratios H (w-r)

theorem ready (hF : H.read f ≠ 0) (hw : m - f.natDegree + (m - f.natDegree) ≤ h)
    (A : Finset (Label s)) (hb : Spaced H (m - f.natDegree) r B turn) :
    Menu A B (catalogue H f m s turn) (2 ^ (m - f.natDegree)) (2 ^ r) := by
  refine ⟨?_,?_⟩
  · intro F hX _ _ _ _
    obtain ⟨c,_,rfl⟩ := mem_image.mp hX
    exact card_flat H (by omega : m - f.natDegree ≤ h) _ _
  · intro F hX i _ j hj j' hj' hn
    obtain ⟨c,_,rfl⟩ := mem_image.mp hX
    by_cases hz : c.2 = 0
    · have h₁ : #(panel H f m turn c i j) ≤ 1 := by
        apply card_le_one.mpr
        simp [panel,flat,hz]
      exact (card_le_card inter_subset_left).trans
        (h₁.trans (Nat.one_le_pow _ _ (by decide)))
    have he : c.2 * turn j' * H.read f / (c.2 * turn j * H.read f) = turn j' / turn j := by
      have h₀ := hb.nz j hj
      field_simp
    exact direction H hw (u:=c.2 * turn j * H.read f) (v:=c.2 * turn j' * H.read f)
      (by rw [he]; exact hb.gap j hj j' hj' hn) _ _

structure Budget (K : Type*) [Fintype K] (s t a b w : ℕ) (ε : ℝ) (M E : ℕ) : Prop where
  fit : ∃ p τ L : ℝ, Rates (a * (Fintype.card K - 1)) (2*a) (a * (b * 2^w)) p τ L M E ∧
    allowance a (Fintype.card K ^ (s*t+1)) (Fintype.card K ^ (s*s+1)) (Fintype.card K) L p ε < 1

theorem allocation {ε : ℝ} {M E : ℕ} (he : 0 < ε) (hF : H.read f ≠ 0)
    (hw : d + e - f.natDegree + (d + e - f.natDegree) ≤ h)
    (hb : Spaced H (d + e - f.natDegree) r B turn)
    (pay : Budget K s t #A #B (d + e - f.natDegree) ε M E) :
    ∃ S, Ports A B (catalogue H f (d+e) s turn) (matrices H f (d+d) s)
      ε (M + #A * (#B * #B * 2 ^ r)) (edgePrice #A M E) S := by
  obtain ⟨p,τ,L,hr,hc⟩ := pay.fit
  apply select _ (ready H hF hw A hb) hr he
  refine lt_of_le_of_lt ?_ hc
  unfold allowance
  gcongr
  · exact card_catalogue _ _ _ _ _
  · exact card_matrices _ _ _ _

end Erdos749.Reed
