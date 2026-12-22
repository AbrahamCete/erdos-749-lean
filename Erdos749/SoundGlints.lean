import Erdos749.SoundGlasshouse

/-! A catalogue independent of the old low degree. -/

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

def allowance (e : ℕ) := 2^(509*e+8)
def subquota (e : ℕ) := 2^(509*e+12)

abbrev Sight (I K : Type) := I × ℕ × ℕ × ℕ × K × K

def sources (L : Finset I) (K : Type) [Fintype K] (h : ℕ) : Finset (Sight I K) :=
  L ×ˢ range (h+1) ×ˢ range (h+1) ×ˢ range (period h+67) ×ˢ univ ×ˢ univ

def facet (H : Place K h) (d : Dial K (period h)) (p : Sight I K) :=
  scan (span h p.2.1) p.2.1 p.1
    (orbit d (flat H p.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)) p.2.2.2.1

def glints (L : Finset I) (H : Place K h) (d : Dial K (period h)) :=
  (sources L K h).image (facet H d)

lemma consume (he : 64 ≤ e) (hh : h ≤ 2^(507*e)) :
    122*e + (h+1+(h+1+(h+7+(h+h)))) ≤ allowance e := by
  have he' : e ≤ 2^(507*e) := Power.relax Nat.lt_two_pow_self.le (by omega)
  have he'' : 256 * 2^(507*e) ≤ allowance e := Power.mul
    (show 256 ≤ 2^8 by decide) le_rfl (by omega)
  omega

lemma glints_size (c : Canvas L e h) (hq : Fintype.card K = 2^h) :
    #(glints L H d) ≤ 2^(allowance e) := by
  apply card_image_le.trans
  rw [sources]
  simp only [card_product,card_range,card_univ,hq]
  have hh : h+1 ≤ 2^(h+1) := Nat.lt_two_pow_self.le
  have hn : period h+67 ≤ 2^(h+7) := by
    rw [period,pow_add]
    have := Nat.one_le_two_pow (n:=h)
    omega
  exact Power.mul c.count (Power.mul hh (Power.mul hh (Power.mul hn
    (Power.mul (le_rfl : 2^h ≤ 2^h) (le_rfl : 2^h ≤ 2^h) le_rfl)
    le_rfl) le_rfl) le_rfl) (consume c.start c.high)

lemma glints_exact (X : Strip I) (hx : X ∈ glints L H d) : Exact L h X := by
  obtain ⟨⟨i,v,w,k,x,y⟩,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨hi,hp⟩ := mem_product.mp hp
  obtain ⟨hv,_⟩ := mem_product.mp hp
  exact scan_exact (Nat.lt_succ_iff.mp (mem_range.mp hv)) (span_le ..) hi _ _

lemma in_glints (hv : v ≤ h) (hi : i ∈ L) (hw : w ≤ h)
    (hk : k < period h / span h v + 67) (x y : K) :
    scan (span h v) v i (orbit d (flat H w x y)) k ∈ glints L H d := by
  refine mem_image.mpr ⟨(i,v,w,k,x,y),?_,rfl⟩
  have hx := Nat.div_le_self (period h) (span h v)
  simp only [sources,mem_product,mem_range,mem_univ]
  exact ⟨hi,Nat.lt_succ_iff.mpr hv,Nat.lt_succ_iff.mpr hw,by omega,trivial,trivial⟩

def Blind (S : WordSet I) (L : Finset I) (e : ℕ) (H : Place K h) (d : Dial K (period h)) :=
  ∀ X ∈ glints L H d, Mark S e X

lemma Blind.short (g : Blind S L e H d) (hh : 0 < h) (hv : v ≤ h) (hi : i ∈ L)
    (hw : w ≤ h) (x y : K) :
    #(shade d S v i ∩ flat H w x y) * 2^v ≤
      69 * broad e * 2^h + 204 * amp e * 2^w * 2^(v-v/2) := by
  have hx : #(orbit d (flat H w x y)) ≤ 2^w :=
    (orbit_size d _).trans (card_flat H hw ..)
  apply (Nat.mul_le_mul_right _ (shade_bound ..)).trans
  refine (fold_price hh hv (fun k hk => g _ (in_glints hv hi hw hk x y))).trans ?_
  gcongr

def overhang (e h w v : ℕ) :=
  69 * broad e * 2^(max h w) + 204 * amp e * 2^w * 2^(v-v/2)

theorem Blind.volume (g : Blind S L e H d) (hh : 0 < h) (hv : v ≤ h) (hi : i ∈ L)
    (hq : Fintype.card K = 2^h) (w : ℕ) {x y : K} (hy : y ≠ 0) :
    #((box w).filter fun f => x+y*H.read f ∈ shade d S v i) * 2^v ≤
      overhang e h w v := by
  refine (Nat.mul_le_mul_right _ (attenuate H w hy hq (shade d S v i) (x:=x))).trans ?_
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ (g.short hh hv hi (min_le_right ..) x y)).trans ?_
  have h₁ : 2^(w-h) * 2^h = 2^(max h w) := by rw [← pow_add]; congr 1; omega
  have h₂ : 2^(w-h) * 2^(min w h) = 2^w := by rw [← pow_add]; congr 1; omega
  rw [overhang,← h₁,← h₂]
  exact le_of_eq (by ring)

end Erdos749.Sound
