import Erdos749.ReedSpacing
import Erdos749.ReedSeam
import Erdos749.ReedFare

/-!
Numerical version of the switch. The new place and generator counts
control the cost, independently of the size of the low modulus.
-/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed
open scoped BigOperators

variable {K : Type*} [Field K] [Fintype K] {s t h w a d e k l : ℕ} (H : Place K h)

lemma low_fault (hq : Fintype.card K = 2^h) (ht : 2*t+6 ≤ h) (hw : w+w ≤ h) :
    (𝔼 b : Fin t → K, fault (tags t) (ratios H (w-(t+3))) (tag b)) ≤ 1 / 8 := by
  let D := ratios H (w-(t+3))
  let v := w-(t+3)
  have he : (0 : K) ∈ D := mem_image.mpr
    ⟨(0,0),mem_product.mpr ⟨zero_mem_box _,zero_mem_box _⟩,by simp⟩
  have ha : #(tags t) ≤ 2^t := by rw [card_tags]; exact Nat.sub_le _ _
  have hd : #D ≤ 2^(v+v) := card_ratios H v
  have hh : 8 * (#(tags t) + #(tags t) * (#(tags t) * (#D + 1))) ≤ Fintype.card K := by
    have hu : 1 ≤ 2^(v+v) := Nat.one_le_pow _ _ (by decide)
    have hx : 2^t ≤ 2^t * (2^t * (2^(v+v) : ℕ)) :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have hv : 8 * (2^t + 2^t * (2^t * (2^(v+v) + 1))) ≤ 2^(t+(t+(v+v))+5) := by
      rw [pow_add _ _ 5,pow_add _ t,pow_add _ t (v+v)]
      nlinarith [Nat.mul_le_mul_left (2^t * 2^t) hu]
    rw [hq]
    exact le_trans (by gcongr)
      (hv.trans (Nat.pow_le_pow_right (by decide) (by unfold v; omega)))
  refine (fault_avg D he).trans ?_
  have hp : (0:ℝ) < Fintype.card K := by positivity
  have hi := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at hi
  field_simp
  linarith

theorem spaced (hq : Fintype.card K = 2^h) (ht : 2*t+6 ≤ h) (hw : w+w ≤ h) :
    ∃ b : Fin t → K, Spaced H w (t+3) (tags t) (fun j => (tag b j)⁻¹) := by
  obtain ⟨b,hb⟩ := pick fun b : Fin t → K =>
    fault (tags t) (ratios H (w-(t+3))) (tag b)
  exact ⟨b,space_of_fee H ((hb.trans (low_fault H hq ht hw)).trans_lt (by norm_num))⟩

def toll (h a s t : ℕ) :=
  Scale.size (h/8) a + #(tags s) * (#(tags t) * #(tags t) * 2^(t+3))

def costSelf (h a s : ℕ) :=
  edgePrice #(tags s) (Scale.size (h/8) a) (Scale.forks a)

variable {f : Word} {u v : Finset Word}

theorem high (hq : Fintype.card K = 2^h) (ha : 256 * a ≤ h) (hs : s + 1 ≤ a)
    (ht : t + 1 ≤ a) (hf : f.Monic) (hF : H.read f ≠ 0)
    (hd : d + d ≤ f.natDegree) (hw : d + e - f.natDegree + (d + e - f.natDegree) ≤ h)
    (hu : Packet u d k) (hv : Packet v e l)
    {b : Fin t → K} (hb : Spaced H (d+e-f.natDegree) (t+3) (tags t)
      (fun j => (tag b j)⁻¹)) :
    ∃ S, Seam H f u v (tags s) (tags t) (fun j => (tag b j)⁻¹)
      (Scale.error a) (2^k * toll h a s t) (2^k * costSelf h a s) S := by
  exact seam H (Scale.error_pos _) hf hF hd hw hu hv hb
    (Scale.budget K hq (by omega) ha hw hs ht
      ((card_tags s).le.trans ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))))
      ((card_tags t).le.trans ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (by omega)))))

theorem switch (hq : Fintype.card K = 2^h) (ha : 256 * a ≤ h) (hs : s + 1 ≤ a)
    (ht : t + 1 ≤ a) (hf : f.Monic) (hF : H.read f ≠ 0)
    (hd : d + d ≤ f.natDegree) (hw : d + e - f.natDegree + (d + e - f.natDegree) ≤ h)
    (hu : Packet u d k) (hv : Packet v e l) :
    ∃ b : Fin t → K, ∃ S, Spaced H (d+e-f.natDegree) (t+3) (tags t)
      (fun j => (tag b j)⁻¹) ∧ Seam H f u v (tags s) (tags t) (fun j => (tag b j)⁻¹)
        (Scale.error a) (2^k * toll h a s t) (2^k * costSelf h a s) S := by
  obtain ⟨b,hb⟩ := spaced H hq (t:=t) (by omega) hw
  obtain ⟨S,hS⟩ := high H hq ha hs ht hf hF hd hw hu hv hb
  exact ⟨b,S,hb,hS⟩

end Erdos749.Reed
