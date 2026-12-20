import Erdos749.MosaicGram

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-! The full product of shades still gives positivity on arbitrary
degree-five squares. This extension is independent of the order of
local observations, once the cutoff R is at least ten. -/

open Quint
variable {X Y S T A B : V} {n i j m R L : ℕ} {a : Coin} {δ ε : ℝ} {D : Finset V}

lemma row_total (h : Control a δ ε) (hr : 10 ≤ R) (hx : X ∈ five S) :
    ∑ Y ∈ (five S).erase X, |matrix a R S X Y| * Quint.charge δ Y ≤
      matrix a R S X X * Quint.charge δ X := by
  apply (sum_le_sum fun Y hy =>
    row_bound h hr hx (mem_erase.mp hy).2 (mem_erase.mp hy).1.symm).trans
  obtain ⟨h₁,h₂⟩ := mem_five.mp hx
  rw [← Finset.mul_sum,row_self a hr h₁ h₂,variance]
  by_cases g : wt a X = 0
  · simp [g]
  rw [mul_assoc,mul_comm (blank a X),sum_add_distrib]
  have hb (Y) (hY : Y ∈ (five S).erase X) := (mem_five.mp (mem_erase.mp hY).2).2
  exact mul_le_mul_of_nonneg_left
    ((add_le_add_right (premium_cost h h₂ g hb) _).trans (bill_bound h h₂ g hb)) (wt_pos a X)

lemma positive_five (h : Control a δ ε) (hr : 10 ≤ R) (S : V) (b : M) :
    0 ≤ E a R S (fsum a S b ^ 2) := by
  have he : E a R S (fsum a S b ^ 2) =
      ∑ X ∈ five S, ∑ Y ∈ five S, b X * b Y * matrix a R S X Y := by
    rw [sq,fsum,Finset.sum_mul,map_sum]
    refine sum_congr rfl fun X _ => ?_
    rw [Finset.mul_sum,map_sum]
    refine sum_congr rfl fun Y _ => ?_
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,map_smul,smul_eq_mul,matrix]
  rw [he]
  exact schur _ _ _ (fun X => h.pos.trans_le (weights h X).1)
    (fun X Y => by rw [matrix,matrix,mul_comm]) (fun _ hx => row_total h hr hx) b

theorem square_five (h : Control a δ ε) (hr : 10 ≤ R) {P : M}
    (hp : Exposure.Polynomial 5 L P) : 0 ≤ E a R (range L) (P^2) := by
  obtain ⟨b,hb⟩ := basis a hp
  have he : E a R (range L) (P^2) = E a R (range L) (fsum a (range L) b ^ 2) := by
    apply Mosaic.cong
    intro F hF
    simp only [Pi.pow_apply,hb _ hF]
  rw [he]
  exact positive_five h hr _ _

lemma inherit_quint (h : Control a δ ε) (hr : 10 ≤ R) {f : M} (hf : Quint.Cone L f) :
    0 ≤ E a R (range L) f := by
  have hc : 8 ≤ R := by omega
  induction hf with
  | old hh => exact ((Mosaic.like a hc L).shield h).positive hh
  | square hh => exact square_five h hr hh
  | @localTest n P q hn hf hh =>
    rw [map_add,(Mosaic.like a hc L).inherit_marked hf,
      ← (Quint.like a L).inherit_marked hf,same_event a hc,← map_add]
    exact (h.level L).positive (.localTest q hn hf hh)
  | add _ _ h₁ h₂ => rw [map_add]; exact add_nonneg h₁ h₂
  | scale hh _ ih => rw [map_smul,smul_eq_mul]; exact mul_nonneg hh ih

end Erdos749.Moment.Mosaic
