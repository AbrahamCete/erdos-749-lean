import Erdos749.SoundGlints

/-! Polynomial prelists for the entire history. The low product is
known modulo the old polynomial and only its first unused place is
sampled. No high reading is imposed on the old polynomial elsewhere. -/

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

open Polynomial
variable {f r₀ : Word} {X Y : Finset Word} {l : ℕ}

def silt (H : Place K h) (d : Dial K (period h)) (f : Word) (X Y : Finset Word)
    (S : WordSet I) (v : ℕ) (i : I) (r₀ : Word) (z : K) :=
  (X ×ˢ Y).filter fun p =>
    (p.1*p.2) %ₘ f = r₀ ∧ z * H.read (p.1*p.2) ∈ shade d S v i

theorem Blind.silt (g : Blind S L e H d) (hh : 0 < h) (hv : v ≤ h) (hi : i ∈ L)
    (hq : Fintype.card K = 2^h) (hF : H.read f ≠ 0) (hf : f.Monic)
    (hx : Packet X a k) (hy : Packet Y b l) (r₀ : Word) {z : K} (hz : z ≠ 0) :
    #(Sound.silt H d f X Y S v i r₀ z) * 2^v ≤
      2^k * overhang e h (a+b-f.natDegree) v := by
  let T := anchor f (a+b) r₀
  let W := (box (a+b-f.natDegree)).filter fun c =>
    z * H.read T + z * H.read f * H.read c ∈ shade d S v i
  have he : Sound.silt H d f X Y S v i r₀ z ⊆
      W.biUnion fun c => (X ×ˢ Y).filter fun p => p.1*p.2 = T + f*c := by
    rintro ⟨p,q⟩ hq'
    obtain ⟨hs,hr,hz'⟩ := mem_filter.mp hq'
    obtain ⟨hp,hq'⟩ := mem_product.mp hs
    obtain ⟨c,hc,he⟩ := correct hf ((hx.shape p hp).mul (hy.shape q hq')) hr
    refine mem_biUnion.mpr ⟨c,mem_filter.mpr ⟨hc,?_⟩,mem_filter.mpr ⟨hs,he⟩⟩
    change z * H.read (p*q) ∈ _ at hz'
    rw [he,map_add,map_mul,mul_add,← mul_assoc] at hz'
    exact hz'
  have hc := (card_le_card he).trans (card_biUnion_le_card_mul _ _ (2^k) fun c _ =>
    hx.pairs hy (T+f*c))
  rw [mul_comm] at hc
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ (g.volume hh hv hi hq _ (mul_ne_zero hz hF))

lemma silt_labelled (g : Blind S L e H d) (hh : 0 < h) (hv : v ≤ h)
    (hq : Fintype.card K = 2^h) (hF : H.read f ≠ 0) (hf : f.Monic)
    (hx : Packet X a k) (hy : Packet Y b l) (R : I → I → Word) (Z : I → I → K)
    (T : Finset ℕ) (σ : I → I → Word → ℕ)
    (hp : ∀ p ∈ T, ∃ i ∈ L, ∃ j ∈ L, ∃ x ∈ X, ∃ y ∈ Y,
      (x*y) %ₘ f = R i j ∧ Z i j ≠ 0 ∧ Z i j * H.read (x*y) ∈ shade d S v i ∧ σ i j y = p) :
    #T * 2^v ≤ #L * #L * (2^k * overhang e h (a+b-f.natDegree) v) := by
  let G (q : I × I) := if Z q.1 q.2 = 0 then ∅ else
    (silt H d f X Y S v q.1 (R q.1 q.2) (Z q.1 q.2)).image fun p => σ q.1 q.2 p.2
  have hs : T ⊆ (L ×ˢ L).biUnion G := by
    intro p hp'
    obtain ⟨i,hi,j,hj,x,hx,y,hy,hr,hz,hw,he⟩ := hp p hp'
    refine mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨hi,hj⟩,?_⟩
    simp only [G,ite_eq_right hz]
    exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hr,hw⟩,he⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [sum_mul,← card_product,← Nat.nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  rintro ⟨i,j⟩ hij
  unfold G
  split
  · simp
  · next hz =>
    apply (Nat.mul_le_mul_right _ card_image_le).trans
    exact g.silt hh hv (mem_product.mp hij).1 hq hF hf hx hy _ hz

end Erdos749.Sound
