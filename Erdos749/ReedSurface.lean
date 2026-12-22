import Erdos749.ReedMargin

/-! Adjacent extension theorem. The low modulus may be a product of
arbitrarily many places. No power of their number appears in the peak. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Power

variable {R : Type*} [CommRing R] [Fintype R] {K : Type*} [Field K] [Fintype K]
    {j h : ℕ} {B : Bed} {f g : Word} {E : Word →+* R} {H : Place K h}

lemma field_deficit (hq : Fintype.card K = 2^h) :
    deficit K = Scale.error h := by
  have hh : 1 ≤ Fintype.card K := Fintype.card_pos
  rw [deficit,proportion,field_volume,Nat.cast_sub hh,Nat.cast_one,hq,Nat.cast_pow,
    Nat.cast_ofNat,Scale.error]
  field_simp
  ring

lemma deficit_prod (R K : Type*) [CommRing R] [Fintype R] [CommRing K] [Fintype K] :
    deficit (R × K) ≤ deficit R + deficit K := by
  have he : proportion (invertible (R × K)) =
      proportion (invertible R) * proportion (invertible K) := by
    simp only [proportion,unit_product,card_product,Fintype.card_prod,Nat.cast_mul,
      div_mul_div_comm]
  unfold deficit
  rw [he]
  have hi := mul_nonneg (deficit_pos R) (deficit_pos K)
  unfold deficit at hi
  linarith

lemma monotone {X Y : Finset R} {ε δ τ : ℝ} {a b c n : ℕ}
    (hh : Nearby X Y ε δ a b c) (he : ε ≤ τ) (hd : δ ≤ τ) (ha : a ≤ n)
    (hb : b ≤ n) (hc : c ≤ n) : Nearby X Y τ τ n n n :=
  ⟨hh.left,hh.right,hh.wide.trans (mul_le_mul_of_nonneg_left he (unit_pop _).le),
    hh.deep.trans (mul_le_mul_of_nonneg_left hd (unit_pop _).le),
    fun z hz => (hh.old z hz).trans ha,fun z hz => (hh.mixed z hz).trans hb,
    fun z hz => (hh.new z hz).trans hc⟩

/-- Two consecutive rows at an arbitrary square-free station. -/
theorem surface (D : Station E f) (D' : Station H.read g) (hg : g.natDegree = h)
    (hB : Clean B) (hE : Safe E B) (hH : Safe H.read B) (hp : IsCoprime f g)
    (hj : 1024 ≤ j) (hu : 2^(1002*j) ≤ f.natDegree)
    (hv : f.natDegree+h ≤ 2^(1002*j+1)) (hw : 256 * precision j ≤ h)
    (hh : h ≤ 2^(507*j)) :
    ∃ (a : Fin (width j) → R) (b : Fin (width j) → R × K)
      (S : Finset (Vertex (Label (width j)) K)),
      Nearby (extension E H (barn B j (f.natDegree/2)) a S)
        (listing (E.prod H.read) (barn B j ((f.natDegree+h)/2)) b)
        (2 * Scale.error j + 4 * (deficit R + Scale.error h))
        (2 * Scale.error j + 4 * (deficit R + Scale.error h))
        (peak j) (peak j) (peak j) := by
  have he : H.read f ≠ 0 := by
    obtain ⟨a,b,he⟩ := hp
    intro hz
    have := congrArg H.read he
    simp [hz,(D'.kernel _).mpr dvd_rfl] at this
  have hq := D'.volume
  rw [hg] at hq
  have hd : (f*g).natDegree = f.natDegree+h := by
    rw [natDegree_mul D.monic.ne_zero D'.monic.ne_zero,hg]
  have hT : Safe (E.prod H.read) B := by
    intro p hu hv
    exact Prod.isUnit_iff.mpr ⟨hE _ hu hv,hH _ hu hv⟩
  have ht := trials_floor D hB hE hj hu (by omega)
  have hz := trials_floor (D.append D' hp) hB hT hj (by omega) (by omega)
  rw [hd] at hz
  have hε := Scale.error_pos j
  have hδ := deficit_pos (R × K)
  let ε := 2 * (Scale.error j + 2 * deficit (R × K))
  have hi : 2^j > (0:ℝ) := by positivity
  obtain ⟨a,b,S,hS⟩ := rows H D (D.append D' hp) hq hw
    (le_rfl : labels j + labels j + 1 ≤ precision j)
    (le_rfl : labels j + labels j + 1 ≤ precision j) he
    (d:=f.natDegree/2) (e:=(f.natDegree+h)/2) (by omega) (by omega) (by omega)
    (barn_packet B _ _) (barn_packet B _ _) (fun _ hx => (barn_safe hH hx).ne_zero)
    (hi.trans_le ht) (hi.trans_le hz) (ε:=ε) (by unfold ε; positivity) (miss ht)
    ((miss hz).trans (by unfold ε; linarith))
  refine ⟨a,b,S,monotone hS ?_ ?_ (self hj hh) (mix hj hh) (listed hj)⟩
  · linarith [tiny j,deficit_pos R,Scale.error_pos h]
  · have hh' := deficit_prod R K
    rw [field_deficit hq] at hh'
    unfold ε
    linarith

end Power

end Erdos749.Reed
