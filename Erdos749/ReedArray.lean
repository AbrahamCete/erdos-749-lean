import Erdos749.ReedDock

/-! The number of tests is controlled by the number of generators of
two binary label lists. Each list may have exponentially many labels. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {K : Type*} [Field K] {h d e s t : ℕ} (H : Place K h)

/-- Binary labels. Nonempty labels will be used in the random construction. -/
abbrev Label (s : ℕ) := Finset (Fin s)

def residue (f x : Word) (a : Fin s → Word) (b : Fin t → Word)
    (i : Label s) (j : Label t) : Word :=
  x * (∑ u ∈ i, a u) * (∑ v ∈ j, b v) %ₘ f

/-- Only the $s t$ tests on pairs of generators are recorded. -/
def readings (H : Place K h) (f x : Word) (a : Fin s → Word) (b : Fin t → Word) :
    Fin s × Fin t → K :=
  fun p => H.read (x * a p.1 * b p.2 %ₘ f)

def decode (m : Fin s × Fin t → K) (i : Label s) (j : Label t) :=
  ∑ u ∈ i, ∑ v ∈ j, m (u,v)

theorem bilinear (f x : Word) (a : Fin s → Word) (b : Fin t → Word)
    (i : Label s) (j : Label t) :
    H.read (residue f x a b i j) = decode (readings H f x a b) i j := by
  unfold residue decode readings
  rw [← modByMonicHom_apply, mul_sum i a, sum_mul]
  simp only [mul_sum, map_sum, modByMonicHom_apply]

def offset (H : Place K h) (f : Word) (m : ℕ) (u : K) :=
  H.read (X ^ m) + (u - H.read (X ^ m %ₘ f))

theorem offset_decode (f x : Word) (a : Fin s → Word) (b : Fin t → Word)
    (i : Label s) (j : Label t) (m : ℕ) :
    H.read (anchor f m (residue f x a b i j)) =
      offset H f m (decode (readings H f x a b) i j) := by
  rw [anchor, map_add, map_sub, bilinear, offset]

/-- A compressed target description. The placement `turn` does not
depend on the sum target. -/
abbrev Code (K : Type*) (s t : ℕ) := (Fin s × Fin t → K) × K

def panel (H : Place K h) (f : Word) (m : ℕ) (turn : Label t → K)
    (data : Code K s t) (i : Label s) (j : Label t) : Finset K :=
  let z := data.2 * turn j
  flat H (m - f.natDegree) (z * offset H f m (decode data.1 i j)) (z * H.read f)

def catalogue [Fintype K] (H : Place K h) (f : Word) (m : ℕ) (s : ℕ)
    (turn : Label t → K) : Finset (Label s → Label t → Finset K) :=
  univ.image (panel H f m turn)

theorem card_catalogue [Fintype K] (f : Word) (m : ℕ) (s : ℕ) (turn : Label t → K) :
    #(catalogue H f m s turn) ≤ Fintype.card K ^ (s*t + 1) := by
  refine card_image_le.trans ?_
  simp [Code, pow_succ]

variable {f : Word} {k l : ℕ} {u v : Finset Word}

/-- The same compressed array predicts every mixed test. -/
theorem board (hf : f.Monic) (hF : H.read f ≠ 0) (hw : d + e - f.natDegree ≤ h)
    (hu : Packet u d k) (hv : Packet v e l)
    (a : Fin s → Word) (b : Fin t → Word) (B : Label s → Finset K)
    (turn : Label t → K) (J : Finset (Label t)) (ht : ∀ j ∈ J, turn j ≠ 0)
    (I : Finset (Label s)) (x : Word) {z : K} (hz : z ≠ 0) :
    ∑ i ∈ I, ∑ j ∈ J, #(contacts H f u v (B i) (residue f x a b i j) (z * turn j)) ≤
      2 ^ k * ∑ i ∈ I, ∑ j ∈ J,
        #(B i ∩ panel H f (d+e) turn (readings H f x a b, z) i j) := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hd := dock H hf hF hw hu hv (B i) (residue f x a b i j) (mul_ne_zero hz (ht j hj))
  rw [offset_decode] at hd
  exact hd

end Erdos749.Reed
