import Erdos749.SoundInk
import Erdos749.ReedPlace

/-! Congruence tests obtained from a small set in the complete digit.
The sum of their widths is controlled even when the period and its
folded width are incommensurable. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}
variable {e : ℕ}
variable {S : WordSet I} {C : Finset (Chart I)} {U : Finset (Strip I)}

variable {N : ℕ} {X : Finset (ZMod N)}

def swipe (m : ℕ) (X : Finset (ZMod N)) (k : ℕ) :=
  (range m).filter fun b => smear N m (b,k) ∈ X

def scan (m v : ℕ) (i : I) (X : Finset (ZMod N)) (k : ℕ) : Strip I :=
  (v, (swipe m X k).image fun b => (v,i,b))

lemma scan_exact (hv : v ≤ h) (hm : m ≤ 2^v) (hi : i ∈ L)
    (X : Finset (ZMod N)) (k : ℕ) : Exact L h (scan m v i X k) := by
  constructor
  · intro x hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
    exact mem_stockade.mpr ⟨hv,hi,(mem_range.mp (mem_filter.mp hb).1).trans_le hm⟩
  · intro x hx
    obtain ⟨b,_,rfl⟩ := mem_image.mp hx
    rfl

lemma scan_bill (hm : Mark S e (scan m v i X k)) :
    #(slice S v m i ∩ swipe m X k) * 2^(v/2) ≤
      broad e * 2^(v/2) + 3*amp e*#(swipe m X k) := by
  have hc : #(slice S v m i ∩ swipe m X k) ≤ #(S ∩ (scan m v i X k).2) := by
    refine card_le_card_of_injOn (fun b => (v,i,b)) ?_ ?_
    · intro b hb
      obtain ⟨hx,hy⟩ := mem_inter.mp hb
      exact mem_inter.mpr ⟨(mem_slice.mp hx).2,mem_image_of_mem _ hy⟩
    · exact fun _ _ _ _ he => (Prod.mk.inj (Prod.mk.inj he).2).2
  exact (Nat.mul_le_mul_right _ hc).trans (hm.trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ card_image_le) _))

lemma smear_unique {b b' k k' : ℕ} (hb : b < m) (hb' : b' < m)
    (hz : smear N m (b,k) = smear N m (b',k'))
    (he : (b+m*k)/N = (b'+m*k')/N) : b=b' ∧ k=k' := by
  have hm := Nat.zero_lt_of_lt hb
  have hh : b+m*k ≡ b'+m*k' [MOD N] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by
      simp only [smear,sub_left_inj] at hz
      rwa [Nat.cast_add,Nat.cast_add])
  have ha := Nat.mod_add_div (b+m*k) N
  rw [hh,he,Nat.mod_add_div] at ha
  have hk := congrArg (· /m) ha
  rw [Nat.add_mul_div_left _ _ hm,Nat.add_mul_div_left _ _ hm,
    Nat.div_eq_of_lt hb,Nat.div_eq_of_lt hb'] at hk
  have : k=k' := by omega
  rw [this] at ha
  omega

lemma swipe_weight (hN : 0 < N) (hm : m ≤ N) (X : Finset (ZMod N)) :
    ∑ k ∈ range (N/m+67), #(swipe m X k) ≤ #X*68 := by
  rw [← card_sigma]
  conv_rhs => rhs; rw [← card_range 68]
  rw [← card_product]
  refine card_le_card_of_injOn (fun p =>
    (smear N m (p.2,p.1),(p.2+m*p.1)/N)) ?_ ?_
  · rintro ⟨k,b⟩ hp
    obtain ⟨hk,hb⟩ := mem_sigma.mp hp
    obtain ⟨hb,hx⟩ := mem_filter.mp hb
    have hk' : k < N/m+67 := mem_range.mp hk
    have hb' : b < m := mem_range.mp hb
    have he := Nat.mul_le_mul_left m hk'
    rw [Nat.mul_succ,mul_add,mul_comm m (N/m)] at he
    have := Nat.div_mul_le_self N m
    refine mem_product.mpr ⟨hx,mem_range.mpr ((Nat.div_lt_iff_lt_mul hN).mpr ?_)⟩
    simp only
    omega
  · rintro ⟨k,b⟩ hp ⟨k',b'⟩ hp' he
    have hb := mem_range.mp (mem_filter.mp (mem_sigma.mp hp).2).1
    have hb' := mem_range.mp (mem_filter.mp (mem_sigma.mp hp').2).1
    obtain ⟨hb,hk⟩ := smear_unique hb hb' (Prod.mk.inj he).1 (Prod.mk.inj he).2
    simp only at hb hk
    rw [hk,hb]

end Erdos749.Sound
