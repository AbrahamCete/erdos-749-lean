import Erdos749.ReedStock

/-! A realized pair of rows with full-period coverage at both volumes. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {R : Type*} [CommRing R] [Fintype R] {K : Type*} [Field K] [Fintype K]
    {f g : Word} {h s t d e k l r m n : ℕ} {u v : Finset Word}
    {E : Word →+* R} (H : Place K h)

def Covers (X : Finset R) (ε : ℝ) : Prop :=
  (#(missing X) : ℝ) ≤ #(invertible R) * ε

lemma extension_covers {a : Fin s → R} {ε δ : ℝ}
    (hu : ∀ p ∈ u, H.read p ≠ 0) (hd : (#(dark (stock E u) a) : ℝ) ≤ #(invertible R) * δ)
    {B : Finset (Label t)} {turn : Label t → K} {S : Finset (Vertex (Label s) K)}
    (W : Seam H f u v (tags s) B turn ε m n S) (he : 0 ≤ ε) :
    Covers (extension E H u a S) (δ + ε) := by
  let X := extension E H u a S
  let U := invertible R
  let q : ℝ := #(invertible K)
  have hq : 0 ≤ q := by unfold q; positivity
  have hh (x : R) (hx : x ∈ U) :
      (#(residueMiss X x) : ℝ) ≤ (if ¬lit (stock E u) a x then 1 else 0) * q + ε*q := by
    by_cases h : lit (stock E u) a x
    · obtain ⟨i,hi,j,hj,hij⟩ := extension_hole H hu S h
      have hh := W.cover i hi j hj
      rw [← field_volume K] at hh
      simp only [not_true_eq_false,h,ite_false,zero_mul,zero_add]
      exact (Nat.cast_le.mpr hij).trans hh.le
    · have h₁ : #(residueMiss X x) ≤ #(invertible K) := card_filter_le _ _
      rw [ite_eq_left h,one_mul]
      exact (Nat.cast_le.mpr h₁).trans (le_add_of_nonneg_right (mul_nonneg he hq))
  unfold Covers
  rw [unit_product,card_product,Nat.cast_mul]
  have h₀ := Nat.cast_le (α:=ℝ) |>.mpr (total_miss X)
  rw [Nat.cast_sum] at h₀
  refine (h₀.trans (sum_le_sum hh)).trans ?_
  rw [sum_add_distrib,← sum_mul,sum_boole,sum_const,nsmul_eq_mul]
  have hs : (#({x ∈ U | ¬lit (stock E u) a x}) : ℝ) ≤ #U * δ := hd
  refine (add_le_add_left (mul_le_mul_of_nonneg_right hs hq) _).trans (le_of_eq ?_)
  unfold U q
  ring

lemma stock_unit : stock E u ⊆ invertible R := inter_subset_right

/-- Two panels in one finite multiplicative cycle, with ordered peaks. -/
structure Nearby (X Y : Finset R) (ε δ : ℝ) (P M Q : ℕ) : Prop where
  left : X ⊆ invertible R
  right : Y ⊆ invertible R
  wide : Covers X ε
  deep : Covers Y δ
  old : ∀ z ∈ invertible R, #(products X X z) ≤ P
  mixed : ∀ z ∈ invertible R, #(products X Y z) ≤ M
  new : ∀ z ∈ invertible R, #(products Y Y z) ≤ Q

theorem rows (D : Station E f) (D' : Station (E.prod H.read) g)
    (hq : Fintype.card K = 2^h) (ha : 256 * r ≤ h) (hs : s+s+1 ≤ r) (ht : t+t+1 ≤ r)
    (hF : H.read f ≠ 0) (hd : d+d ≤ f.natDegree) (he : e+e ≤ g.natDegree)
    (hw : d+e-f.natDegree + (d+e-f.natDegree) ≤ h)
    (hu : Packet u d k) (hv : Packet v e l) (hc : ∀ p ∈ u, H.read p ≠ 0)
    (hx : 0 < trialsMean s (stock E u)) (hy : 0 < trialsMean t (stock (E.prod H.read) v))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : missRate s (stock E u) ≤ δ)
    (hr : missRate t (stock (E.prod H.read) v) ≤ ε / 2) :
    ∃ (a : Fin (s+s) → R) (b : Fin (t+t) → R × K)
      (S : Finset (Vertex (Label (s+s)) K)),
      Nearby (extension E H u a S) (listing (E.prod H.read) v b) (δ + Scale.error r) ε
        (2^k * costSelf h r (s+s)) (2^k * toll h r (s+s) (t+t))
        (#(tags (t+t)) * (#(tags (t+t)) * 2^l)) := by
  obtain ⟨a,hal⟩ := bright (show stock E u ⊆ invertible R from inter_subset_right) hx
  let π := (RingHom.snd R K).toAddMonoidHom
  have hp : Function.Surjective π := fun y => ⟨(0,y),rfl⟩
  obtain ⟨b,hbl,hb⟩ := bright_spaced H hq (by omega : 2*(t+t)+6 ≤ h) hw π hp
    (show stock (E.prod H.read) v ⊆ invertible (R × K) from stock_unit) hy hε hr
  obtain ⟨S,hS⟩ := high H hq ha hs ht D.monic hF hd hw hu hv hb
  have hh : (fun j => (tag (π ∘ b) j)⁻¹) = fun j => (tag b j).2⁻¹ :=
    funext fun j => congrArg Inv.inv (second_tag b j).symm
  have hn : ∀ j ∈ tags (t+t), (tag b j).2 ≠ 0 := by
    intro j hj
    have := hb.nz j hj
    rw [second_tag]
    exact fun hz => this (by change (tag (Prod.snd ∘ b) j)⁻¹ = 0; rw [hz,inv_zero])
  rw [hh] at hS
  refine ⟨a,b,S,sale_inside ..,sale_inside ..,
    extension_covers H hc (hal.trans (mul_le_mul_of_nonneg_left hδ (unit_pop _).le))
      hS (Scale.error_pos _).le,
    (Nat.cast_le.mpr (card_le_card (listing_missing b))).trans hbl.le,
    fun _ hz => self_cap H D hS a hz,fun _ hz => next_cap H D a b hS hn hz,
    fun z _ => listing_cap D' he hv b z⟩

end Erdos749.Reed
