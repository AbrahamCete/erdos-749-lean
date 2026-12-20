import Erdos749.HorizonWeight
import Erdos749.HorizonSeparated

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Horizon

open Mosaic Quint Localize Sextet
variable {X Y S T D P Q I U Z : V} {i j q m n k N R H L s t a₁ a₂ a₃ : ℕ}
  {a : Coin} {K δ σ c b : ℝ} {C G : Finset V}
  {B u r ε : ℝ}

def trim (a : Coin) (s : ℕ) : Coin where
  p i := if s ≤ i then a.p i else 0
  pos i := by split; exact a.pos _; exact le_rfl
  bound i := by split; exact a.bound _; exact zero_le_one

def price (B : ℝ) := 10000000000*(1+41*B)

lemma Upper.pos (h : Upper a B) : 0 ≤ B := le_trans (by positivity) (h 0)

lemma Upper.trim (h : Upper a B) (hs : 0 < s) : Size (trim a s) (41*s) 1 (price B) := by
  have hp := h.pos
  refine ⟨zero_lt_one,le_rfl,(Horizon.trim a s).bound,?_,?_⟩
  · unfold price;linarith
  have hh (i) (_ : i ∈ range (41*s)) : (Horizon.trim a s).p i ^ 2 ≤ B/s := by
    change (if s ≤ i then a.p i else 0)^2 ≤ B/s
    split
    next hi =>
      have he : (s:ℝ) ≤ i := by exact_mod_cast hi
      rw [le_div_iff₀ (by positivity),mul_comm]
      exact (mul_le_mul_of_nonneg_right (by linarith : (s:ℝ) ≤ i+1) (sq_nonneg _)).trans (h i)
    simp only [zero_pow (by decide : 2 ≠ 0)]
    positivity
  apply (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ hh)
    (by norm_num : (0:ℝ) ≤ 10000000000)).trans
  rw [nsmul_eq_mul,card_range]
  push_cast
  unfold price
  field_simp
  linarith [show 0 ≤ (s:ℝ) by positivity]

lemma trimmed (a : Coin) (hr : 12 ≤ R) (hx : X ∈ six N) (hy : Y ∈ six N)
    (h : ∀ i ∈ X ∪ Y, s ≤ i) :
    matrix a R (range N) X Y = matrix (trim a s) R (range N) X Y := by
  have hs := (small_iff.mp hx).1
  have ht := (small_iff.mp hy).1
  have hc := (both hx hy).trans hr
  rw [row a hs ht hc,row (trim a s) hs ht hc]
  have hw : wt a (X ∪ Y) = wt (trim a s) (X ∪ Y) :=
    prod_congr rfl fun i hi => (ite_eq_left (h i hi)).symm
  rw [hw]
  congr 1
  refine sum_congr rfl fun J hJ => ?_
  have he : J ⊆ X ∪ Y := (mem_powerset.mp hJ).trans (shared_sub X Y)
  have he' : shared X Y \ J ⊆ X ∪ Y := sdiff_subset.trans (shared_sub _ _)
  have hb : blank a J = blank (trim a s) J := by
    refine prod_congr rfl fun i hi => ?_
    simp only [trim,ite_eq_left (h i (he hi))]
  have hl : taper a (shared X Y \ J) = taper (trim a s) (shared X Y \ J) := by
    refine prod_congr rfl fun i hi => ?_
    simp only [trim,ite_eq_left (h i (he' hi))]
  rw [bargain,hb,hl,bargain]

lemma Upper.row_bound (h : Upper a B) (hr : 12 ≤ R) (hi : i < q)
    (hn : 41*(q*m) ≤ N) (hx : X ∈ family i q m) :
    ∑ Y ∈ family i q m, |matrix a R (range N) X Y| ≤ price B ^ 7 * wt a X := by
  let s := q*m
  have ha := induced hi hx
  have hs : 0 < s := by
    obtain ⟨_,_,_,_,_,_,he⟩ := ha
    exact (show 0 < q by omega).trans_le he.scale
  have hc : family i q m ⊆ six (41*s) := fun _ hy => at_scale hi le_rfl hy
  have hu := (h.trim hs).filtered hr (range_mono hn) (hc hx) hc (Or.inr rfl)
  have hw : wt a X = wt (Horizon.trim a s) X := by
    refine prod_congr rfl fun j hj => ?_
    have he : s ≤ j := le_trans (by unfold s;omega) (ha.zone hj).1
    exact (ite_eq_left he).symm
  rw [one_mul,← hw] at hu
  apply le_trans _ hu
  refine sum_le_sum fun Y hy => le_of_eq (congrArg abs ?_)
  apply trimmed a hr (at_scale hi hn hx) (at_scale hi hn hy)
  intro j hj
  apply le_trans (show s ≤ 4*(q*m) by unfold s;omega)
  rcases mem_union.mp hj with hh|hh
  · exact (ha.zone hh).1
  exact ((induced hi hy).zone hh).1

lemma entry (a : Coin) (hr : 12 ≤ R) (hi : i < q) (hx : anchor i q ⊆ range N)
    (hn : 41*(q*m) ≤ N) (hy : Y ∈ family i q m) :
    matrix a R (range N) (anchor i q) Y = -(wt a (anchor i q) * wt a Y)/2 := by
  have hh := induced hi hy
  obtain ⟨hd,hb⟩ := hh.endpoints
  have he := (Quint.balanced_iff.mp hb).1
  have hs : shared (anchor i q) Y = ∅ := disjoint_iff_inter_eq_empty.mp hd
  have hu : anchor i q ∪ Y ≠ ∅ := by intro hf;rw [hf,card_empty] at he;omega
  rw [row a hx (small_iff.mp (at_scale hi hn hy)).1 (by omega),hs,
    powerset_empty,sum_singleton,sdiff_empty,signed_small he.le,
    Quint.coeff,ite_eq_right hu,zero_add,bump_eight he,Quint.eight,ite_eq_left hb]
  have hw : wt a (anchor i q ∪ Y) = wt a (anchor i q) * wt a Y := prod_union hd
  rw [hw,show bargain a ∅ ∅ = 1 by simp [bargain,blank,taper]]
  ring

end Erdos749.Moment.Horizon
