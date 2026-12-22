import Erdos749.SoundIncidence

/-! Transporting the adjacent mixed estimate from cyclic selectors to
the multiplicative high field. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}
variable {e : ℕ}
variable {S : WordSet I} {C : Finset (Chart I)} {U : Finset (Strip I)}
variable {K : Type} [Field K] [Fintype K] {N c : ℕ}
open Glass
variable {H : Place K h} {d : Dial K (period h)}

abbrev Tags (e : ℕ) := Label (Power.width e)
abbrev names (e : ℕ) := tags (Power.width e)

lemma mixing_mark {X : I → I → Finset K}
    (c : Canvas L e h) (hs : ∀ i ∈ L, ∀ j ∈ L, #(X i j) ≤ 2^(h/2))
    (ho : ∀ i ∈ L, ∀ j ∈ L, ∀ j' ∈ L, j ≠ j' → #(X i j ∩ X i j') ≤ 2^(122*e+3))
    (ht : Mark S e (mixing L d X)) :
    ∑ i ∈ L, ∑ j ∈ L, #(keys d S i ∩ X i j) ≤ roundPrice e := by
  apply (mixing_sum S d ho).trans
  have hm : #(S ∩ (mixing L d X).2) ≤ broad e + 3*amp e*#L*#L := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.two_pow_pos (h/2))
    have hb := mixing_card d hs
    rw [add_mul,mul_assoc (3*amp e*#L),mul_assoc (3*amp e)]
    exact ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hb) _)
  have he := c.start
  have hi := c.count
  have hs' := Power.mul hi hi (show 122*e+122*e ≤ 244*e by omega)
  have hu := Power.mul (show 3 ≤ (2:ℕ)^2 by decide) (le_refl (amp e))
    (show 2+e ≤ e+2 by omega)
  have hm' := Power.mul hu hs' (show e+2+244*e ≤ 509*e+24 by omega)
  rw [← mul_assoc] at hm'
  have hn := Power.add (le_refl (broad e)) hm' (le_refl (509*e+25))
  have hj := Power.mul hs' (le_refl (2^(122*e+3))) (show 244*e+(122*e+3) ≤ 366*e+3 by omega)
  exact Power.add (hm.trans hn) (Power.mul hi hj (by omega)) (show 509*e+25+1 ≤ 509*e+48 by omega)

def measures (H : Place K h) (d : Dial K (period h)) (f : Word) (m e : ℕ)
    (ξ : Tags e → K) :=
  (catalogue H f m (Power.width e) ξ).image (mixing (names e) d)

lemma measure_exact {f : Word} {ξ : Tags e → K} {X : Strip (Tags e)}
    (hw : h ≤ w) (hx : X ∈ measures H d f m e ξ) :
    Exact (names e) w X := by
  obtain ⟨_,_,rfl⟩ := mem_image.mp hx
  exact mixing_exact hw

lemma adjacent {f : Word} {ξ : Tags e → K} {U V : Finset Word} {l : ℕ}
    (c : Canvas (names e) e h) (hf : f.Monic) (hF : H.read f ≠ 0)
    (hw : a+b-f.natDegree+(a+b-f.natDegree) ≤ h)
    (hu : Packet U a k) (hv : Packet V b l) (A B : Fin (Power.width e) → Word)
    (hs : Spaced H (a+b-f.natDegree) (Power.width e+3) (names e) ξ)
    {S : WordSet (Tags e)} (hM : ∀ X ∈ measures H d f (a+b) e ξ, Mark S e X)
    (x : Word) {z : K} (hz : z ≠ 0) :
    ∑ i ∈ names e, ∑ j ∈ names e,
      #(contacts H f U V (keys d S i) (residue f x A B i j) (z*ξ j)) ≤
      2^k * roundPrice e := by
  refine (board H hf hF (by omega : a+b-f.natDegree ≤ h) hu hv A B
    (keys d S) ξ _ hs.nz (names e) x hz).trans (Nat.mul_le_mul_left _ ?_)
  let X := panel H f (a+b) ξ (readings H f x A B,z)
  have hx : X ∈ catalogue H f (a+b) (Power.width e) ξ :=
    mem_image.mpr ⟨_,mem_univ _,rfl⟩
  have t := Erdos749.Reed.ready H hF hw (names e) hs
  refine mixing_mark c ?_ ?_ (hM _ (mem_image_of_mem _ hx))
  · exact fun i hi j hj => (t.size _ hx i hi j hj).trans (Nat.pow_le_pow_right (by decide)
      (by omega))
  · rw [show 122*e=Power.width e by unfold Power.width Power.labels; omega]
    exact t.overlap _ hx

end Erdos749.Sound
