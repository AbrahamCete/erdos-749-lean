import Erdos749.SoundMixed

/-! A bilinear array describes the logarithmic rotations at all pairs
of labels. The number of selectors needed for the entire arc is one. -/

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
variable {f : Word} {ξ : Tags e → K}


def tableau (d : Dial K (period h)) (X : I → I → K) : Chart I :=
  fun i j => index d (X i j)

def tables (H : Place K h) (d : Dial K (period h)) (f : Word) (m e : ℕ) :=
  repairs h ((matrices H f m (Power.width e)).image (tableau d))

lemma repairs_mem {C : Finset (Chart I)} {Z : Chart I} (h : ℕ)
    (hz : Z ∈ C) (hk : k < 3) : amended h k Z ∈ repairs h C :=
  mem_image.mpr ⟨(k,Z),mem_product.mpr ⟨mem_range.mpr hk,hz⟩,rfl⟩

lemma repairs_card (h : ℕ) (C : Finset (Chart I)) : #(repairs h C) ≤ 3 * #C := by
  apply card_image_le.trans
  rw [card_product,card_range]

lemma tables_mem (d : Dial K (period h)) (H : Place K h)
    (f : Word) (m e : ℕ) (D : Code K (Power.width e) (Power.width e)) (hk : k < 3) :
    amended h k (tableau d (scores H f m D)) ∈ tables H d f m e :=
  repairs_mem _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ D))) hk

omit [Field K] in
lemma array_size (c : Canvas L e h) (hq : Fintype.card K = 2^h) :
    Fintype.card K ^ (Power.width e * Power.width e + 1) ≤ 2^(allowance e) := by
  have he := c.start
  have hw : Power.width e ≤ 2^(e+3) := by
    have hu : Power.width e ≤ 2^(e-4+7) := by
      have hh := Power.widen (e-5)
      have hd : 2^(e-5+7+1) = 2^(e-5+7)*2 := pow_succ ..
      rw [show e-4+7=e-5+7+1 by omega,hd]
      unfold Power.precision Power.width Power.labels at *
      omega
    rwa [show e+3=e-4+7 by omega]
  rw [hq,← pow_mul]
  have hw' := Power.mul hw hw le_rfl
  have hh : Power.width e * Power.width e + 1 ≤ 2^(e+3+(e+3)+1) :=
    Power.add hw' Nat.one_le_two_pow le_rfl
  exact Nat.pow_le_pow_right (by decide) (Power.mul c.high hh (by omega))

lemma tables_size (c : Canvas L e h) (hq : Fintype.card K = 2^h) :
    #(tables H d f m e) ≤ 2^(subquota e) := by
  apply (repairs_card ..).trans
  have ha : #((matrices H f m (Power.width e)).image (tableau d)) ≤ 2^(allowance e) :=
    card_image_le.trans ((card_matrices H f m (Power.width e)).trans (array_size c hq))
  apply Power.mul (show 3 ≤ 2^2 by decide) ha
  have ht : 2*allowance e ≤ subquota e := Power.mul (le_refl (2^1)) le_rfl (by omega)
  have := Nat.lt_two_pow_self (n:=509*e+8)
  unfold allowance at *
  omega

lemma strip_size (c : Canvas (names e) e h) (hq : Fintype.card K = 2^h) :
    #(glints (names e) H d ∪ measures H d f m e ξ) ≤ 2^(subquota e) := by
  have ha : #(measures H d f m e ξ) ≤ 2^(allowance e) :=
    card_image_le.trans ((card_catalogue H f m (Power.width e) ξ).trans (array_size c hq))
  have ht : 2*allowance e ≤ subquota e := Power.mul (le_refl (2^1)) le_rfl (by omega)
  have hp : 1 ≤ allowance e := Nat.one_le_two_pow
  exact (card_union_le _ _).trans (Power.add (glints_size c hq) ha (by omega))

lemma Exact.weak {X : Strip I} (s : Exact L h X) (hw : h ≤ w) :
    Exact L w X := by
  refine ⟨?_,s.2⟩
  rintro ⟨v,i,b⟩ hx
  obtain ⟨hv,hi,hb⟩ := mem_stockade.mp (s.1 hx)
  exact mem_stockade.mpr ⟨hv.trans hw,hi,hb⟩

lemma strip_exact (hw : h ≤ w) {X : Strip (Tags e)}
    (hx : X ∈ glints (names e) H d ∪ measures H d f m e ξ) : Exact (names e) w X := by
  rcases mem_union.mp hx with hx | hx
  · exact (glints_exact X hx).weak hw
  · exact measure_exact hw hx

end Erdos749.Sound
