import Erdos749.SoundTower
import Erdos749.TridentSupply

/-! A constant-price stationary cyclic square, obtained by specializing
the older Trident supply to an empty testing list. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}


def tire (u : ℕ) := Trident.shifts 5000 u *
    (Trident.shifts 5000 u * (u * (2 * 2^5000) * Trident.ceiling))

set_option exponentiation.threshold 11000 in
lemma tire_pos (hu : 0 < u) : 0 < tire u := by
  have hh : 0 < Trident.shifts 5000 u := Nat.succ_pos _
  exact Nat.mul_pos hh (Nat.mul_pos hh (Nat.mul_pos (Nat.mul_pos hu
    (Nat.mul_pos (by decide) (Nat.two_pow_pos _))) Trident.ceiling_pos))

set_option exponentiation.threshold 11000 in
theorem wheels :
    ∃ c > 0, ∀ D : ℕ, 250 ≤ D → ∀ R : ℕ, 2^(100*D) < R → R ≤ 2^(100*D+1) →
      ∃ A : Finset (ZMod R), Page.Covers A A ∧ Trellis.Bound A A c := by
  refine ⟨_,tire_pos (Nat.two_pow_pos 10001),?_⟩
  intro D hD R hl hu
  let : NeZero R := ⟨(Nat.lt_of_le_of_lt (by omega) hl).ne'⟩
  have hn : 4^(50*D) = 2^(100*D) := by
    rw [show 100*D=2*(50*D) by omega,pow_mul 2]; rfl
  obtain ⟨p,hp,hp',_,ha,hb⟩ :=
    Trellis.radix_prime (show 12500 ≤ 50*D by omega)
  let : Fact p.Prime := ⟨hp⟩
  have ht : R ≤ 2^10001*p^5000 := by
    rw [pow_succ'] at hu
    rw [hn] at hb
    exact hu.trans ((Nat.mul_le_mul_left 2 hb).trans (by rw [← mul_assoc,← pow_succ']))
  have hw : Trellis.Lists p (∅ : Finset (Finset (ZMod R))) ∅ :=
    ⟨by simp,by simp,by simp,by simp⟩
  obtain ⟨Ω,_,⟨a⟩,f,hf,hc,_⟩ :=
    Trident.words hp' (Nat.two_pow_pos 10001) ((ha.trans hn.le).trans hl.le) ht hw
  exact ⟨f a,hf a a,hc a a⟩

lemma covers_size [NeZero R] (hA : Page.Covers A A) : R ≤ #A * #A := by
  rw [← card_product]
  conv_lhs => rw [← ZMod.card R,← card_univ]
  refine card_le_card_of_surjOn (fun z : ZMod R × ZMod R => z.1+z.2) ?_
  intro t _
  obtain ⟨a,ha,b,hb,he⟩ := hA t
  exact ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,he⟩

def axle (n R p : ℕ) (A : Finset (ZMod R)) (σ : ℕ → ZMod R) :=
  (range R).filter fun z => ((p+n*z:ℕ) : ZMod R) - σ p ∈ A

lemma axle_onto [NeZero R] (hn : R.Coprime n) (p : ℕ) (σ : ℕ → ZMod R)
    {z : ZMod R} (hz : z ∈ A) :
    ∃ i ∈ axle n R p A σ, ((p+n*i:ℕ) : ZMod R) - σ p = z := by
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime _ _).mpr hn.symm
  let x := (↑(u⁻¹) : ZMod R) * (z + σ p - p)
  have he : ((p+n*x.val:ℕ) : ZMod R) - σ p = z := by
    rw [Nat.cast_add,Nat.cast_mul,ZMod.natCast_zmod_val,← hu]
    unfold x
    rw [← mul_assoc,Units.mul_inv,one_mul]
    abel
  exact ⟨x.val,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),he.symm ▸ hz⟩,he⟩

lemma axle_near [NeZero R] (hn : R.Coprime n) (hA : Page.Covers A A)
    (p q : ℕ) (σ : ℕ → ZMod R) :
    Near R (axle n R p A σ) (axle n R q A σ) 0 := by
  have hz : blanks R (axle n R p A σ) (axle n R q A σ) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro t ht
    obtain ⟨x,hx,y,hy,he⟩ := hA (((p+n*t+q:ℕ):ZMod R) - σ p - σ q)
    obtain ⟨i,hi,rfl⟩ := axle_onto hn p σ hx
    obtain ⟨j,hj,rfl⟩ := axle_onto hn q σ hy
    refine (mem_filter.mp ht).2 ⟨(i,j),mem_ways.mpr ⟨hi,hj,?_⟩⟩
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add]
    apply ((ZMod.isUnit_iff_coprime ..).mpr hn.symm).mul_left_cancel
    simp only [Nat.cast_add,Nat.cast_mul] at he
    linear_combination he
  simp [Near,hz]

end Erdos749.Sound
