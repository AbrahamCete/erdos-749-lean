import Erdos749.PrismCircle
import Erdos749.PrismPack

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Prism

/-! A digit consists of a fine part in [0,R) and a field value.
At a fixed target the possible coarse shifts overlap at most at
a single fine part, even with an unknown incoming carry. -/

variable {p R n H c x y : ℕ} [Fact p.Prime] {a b : ZMod p}

def glue (R : ℕ) (a : ZMod p) (x : ℕ) := x+R*a.val

def choices (R n : ℕ) (b : Bool) :=
  if b then Ico (n%R) R else range (n%R+1)

def coarse (p R n : ℕ) (b : Bool) : ZMod p := ((n/R : ℕ) : ZMod p) - b.toNat

lemma glue_lt (a : ZMod p) (hx : x < R) : glue R a x < R*p :=
  small hx a.val_lt

lemma glue_inj (hx : x < R) (hy : y < R) (h : glue R a x = glue R b y) :
    x = y ∧ a = b :=
  ⟨(pair_inj hx hy h).1,ZMod.val_injective _ (pair_inj hx hy h).2⟩

lemma shifts (hR : 0 < R) (n : ℕ) :
    ∑ b, (choices R n b).card = R+1 := by
  have hh := Nat.mod_lt n hR
  simp [choices]
  omega

lemma shift (hx : x < R) (hy : y < R)
    (h : Near (R*p) n (glue R a x) (glue R b y)) :
    ∃ j : Bool, x ∈ choices R n j ∧ a+b = coarse p R n j := by
  obtain ⟨c,hc,he⟩ := h
  have hp : 0 < R := by omega
  have hl : (x+y+c)%R = n%R := by
    obtain ⟨_,ht⟩ := (show c ≤ 1 ∧ _ from ⟨hc,he⟩)
    unfold glue at ht
    rw [show x+R*a.val+(y+R*b.val)+c=x+y+c+R*(a.val+b.val) by ring] at ht
    have hh := Nat.ModEq.of_dvd (dvd_mul_right R p)
      (show x+y+c+R*(a.val+b.val) ≡ n [MOD R*p] from ht)
    simpa [Nat.ModEq] using hh
  have hh := congrArg (· / R) he
  unfold glue at hh
  rw [show x+R*a.val+(y+R*b.val)+c=x+y+c+R*(a.val+b.val) by ring,
    Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,Nat.add_mul_div_left _ _ hp] at hh
  have ht := (ZMod.natCast_eq_natCast_iff _ _ p).mpr hh
  simp only [Nat.cast_add,ZMod.natCast_zmod_val] at ht
  have hs := carry hx hy hc
  have hz := Nat.mod_add_div (x+y+c) R
  rw [hl] at hz
  rcases Nat.eq_zero_or_pos ((x+y+c)/R) with h₀|h₁
  · rw [h₀,mul_zero] at hz
    refine ⟨false,mem_range.mpr (by omega),?_⟩
    simpa [coarse,h₀] using ht
  have h₀ : (x+y+c)/R = 1 := by omega
  rw [h₀,mul_one] at hz
  refine ⟨true,mem_Ico.mpr ⟨by omega,hx⟩,?_⟩
  rw [coarse,eq_sub_iff_add_eq,add_comm]
  simpa [h₀] using ht

def band (R H : ℕ) := Ico (R/2-H) (R/2)
lemma band_sub (R H : ℕ) : band R H ⊆ range R :=
  fun i hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le (by omega))
lemma band_card (h : 2*H ≤ R) : (band R H).card = H := by
  rw [band,Nat.card_Ico]
  omega

lemma central_digit (hx : x ∈ band R H) (a : ZMod p) (hc : c ≤ 1) :
    coarse p R (2*glue R a x+c) false = 2*a ∧
    R ≤ (choices R (2*glue R a x+c) false).card+2*H := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hx
  have hh : x+x+c < R := by omega
  rw [coarse,glue,split_target (show x < R by omega),Nat.div_eq_of_lt hh,add_zero]
  constructor
  · simp
  rw [choices,show 2*(x+R*a.val)+c=x+x+c+R*(2*a.val) by ring,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hh]
  simp
  omega

end Erdos749.Moment.Prism
