import Erdos749.ReefWeather
import Erdos749.TridentSupply

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Beacon
open Trellis Trident
open Packets.Lift (Slopes)


variable {a b c d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

/-! Encode compatible slices of ZMod N. A colour records which half of
each *prefix remainder* contains the word. For fixed colours of the two
summands, the group sum then determines the exact sum of their decoded
vectors. This does not require the reading to be invertible. -/

def half (n x : ℕ) : Bool := decide (2*x < n)

lemma exact_residue {x y u v : ℕ} (hx : x < n) (hy : y < n) (hu : u < n) (hv : v < n)
    (h : x+y ≡ u+v [MOD n]) (h₁ : half n x = half n u) (h₂ : half n y = half n v) :
    x+y = u+v := by
  have hh (a b : ℕ) (ha : a < n) (hb : b < n) :
      a+b = (a+b)%n ∨ a+b = (a+b)%n+n := by
    by_cases hab : a+b < n
    · exact .inl (Nat.mod_eq_of_lt hab).symm
    · right
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
      omega
  have hi := hh x y hx hy
  have hj := hh u v hu hv
  change (x+y)%n = (u+v)%n at h
  simp only [half,decide_eq_decide] at h₁ h₂
  omega

lemma sum_quotient {x y u v : ℕ} (hn : 0 < n) (h : x+y = u+v)
    (h₁ : half n (x%n) = half n (u%n)) (h₂ : half n (y%n) = half n (v%n)) :
    x/n + y/n = u/n + v/n := by
  have hh : x%n + y%n ≡ u%n + v%n [MOD n] := by
    unfold Nat.ModEq
    rw [← Nat.add_mod,← Nat.add_mod,h]
  have he := exact_residue (Nat.mod_lt x hn) (Nat.mod_lt y hn)
    (Nat.mod_lt u hn) (Nat.mod_lt v hn) hh h₁ h₂
  apply Nat.eq_of_mul_eq_mul_left hn
  have hx := Nat.mod_add_div x n
  have hy := Nat.mod_add_div y n
  have hu := Nat.mod_add_div u n
  have hv := Nat.mod_add_div v n
  rw [mul_add,mul_add]
  omega

abbrev Hue (d : ℕ) := Bool × (Fin d → Bool)

def hue (p d : ℕ) (x : ZMod N) : Hue d :=
  (half N x.val,fun i => half (p^i.val) (x.val % p^i.val))

lemma hue_exact [NeZero N] [NeZero p] {x y u v : ZMod N}
    (h : x+y = u+v) (h₁ : hue p d x = hue p d u) (h₂ : hue p d y = hue p d v) :
    decode p d x + decode p d y = decode p d u + decode p d v := by
  have hh : x.val+y.val ≡ u.val+v.val [MOD N] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using h)
  have he := exact_residue x.val_lt y.val_lt u.val_lt v.val_lt hh
    (congrArg Prod.fst h₁) (congrArg Prod.fst h₂)
  funext i
  simp only [decode,digits,Pi.add_apply,← Nat.cast_add]
  exact congrArg Nat.cast (sum_quotient (pow_pos (NeZero.pos p) i.val) he
    (congrFun (congrArg Prod.snd h₁) i) (congrFun (congrArg Prod.snd h₂) i))

def slice (p d : ℕ) (X : Finset (ZMod N)) : Finset (ZMod N) :=
  X.filter fun x => hue p d x = Classical.choose (univ.exists_max_image
    (fun c => (X.filter fun x => hue p d x = c).card) univ_nonempty)

lemma slice_sub (p d : ℕ) (X : Finset (ZMod N)) : slice p d X ⊆ X := filter_subset ..

lemma slice_hue {X : Finset (ZMod N)} {x y : ZMod N}
    (hx : x ∈ slice p d X) (hy : y ∈ slice p d X) : hue p d x = hue p d y :=
  (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm

lemma slice_size (p d : ℕ) (X : Finset (ZMod N)) :
    X.card ≤ (slice p d X).card * (2*2^d) := by
  have h := univ.exists_max_image
    (fun c => (X.filter fun x => hue p d x = c).card) univ_nonempty
  have he : (univ : Finset (Hue d)).card = 2*2^d := by simp [Hue]
  rw [← he]
  exact card_le_mul_card_image_of_maps_to (f:=hue p d)
    (fun _ _ => mem_univ _) _ h.choose_spec.2

end Erdos749.Beacon
