import Erdos749.TrellisWords
import Erdos749.TrellisWidth

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis


open scoped BigOperators
variable {m p : ℕ} {V : Type} {A B : Finset (Finset V)}

set_option exponentiation.threshold 11000

structure Sized (m : ℕ) (A B : Finset (Finset V)) : Prop where
  ordinary : A.card ≤ 2^(m/14)
  small : B.card ≤ 2^(5*m)
  regular : ∀ s ∈ A, s.card ≤ 2^(m+m/5000)
  rare : ∀ s ∈ B, s.card ≤ 2^(m-m/70)

lemma Sized.lists (h : Sized m A B) (hm : 100000000 ≤ m)
    (hp : 2^(m/2500-1) ≤ p) : Lists p A B := by
  have hg (i j : ℕ) (he : i ≤ (m/2500-1)*j) : 2^i ≤ p^j := by
    refine le_trans ?_ (Nat.pow_le_pow_left hp j)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) he
  refine ⟨h.ordinary.trans (hg _ _ ?_), h.small.trans (hg _ _ ?_),
    fun s hs => (h.regular s hs).trans (hg _ _ ?_),
    fun s hs => (h.rare s hs).trans (hg _ _ ?_)⟩ <;> omega

end Erdos749.Trellis
