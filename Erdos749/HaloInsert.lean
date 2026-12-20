import Erdos749.HaloChip

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Halo

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ}

/-- Multiplication by a chip on centered coefficients. -/
def takeOut (a : Coin) (X e : V) := ∏ i ∈ X ∩ e, (1 - a.p i)

lemma unit_product {g : ℕ → ℝ} (h : ∀ i, g i ∈ Set.Icc (0:ℝ) 1) (X : V) :
    ∏ i ∈ X, g i ≤ 1 := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert i X hi ih =>
    rw [prod_insert hi]
    simpa only [mul_one] using mul_le_mul (h i).2 ih
      (prod_nonneg fun j _ => (h j).1) zero_le_one

lemma take_bound (a : Coin) (X e) : |takeOut a X e| ≤ 1 := by
  rw [takeOut,abs_of_nonneg (prod_nonneg fun i _ => sub_nonneg.mpr (a.bound i))]
  exact unit_product (fun i => ⟨sub_nonneg.mpr (a.bound i),sub_le_self _ (a.pos i)⟩) _

lemma separate (a : Coin) (X e) :
    Marked.test e * wick a X = takeOut a X e • (Marked.test e * wick a (X \ e)) := by
  funext F
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul,Marked.test]
  split
  next h =>
    have hh : takeOut a X e = wick a (X ∩ e) F := by
      exact prod_congr rfl fun i hi => by rw [bit,ite_eq_left (h (mem_inter.mp hi).2)]
    rw [hh,one_mul,one_mul,mul_comm]
    unfold wick
    rw [← prod_union (sdiff_disjoint.mono_right inter_subset_right),sdiff_union_inter]
  next => simp

lemma enter (a : Coin) (X e) :
    Marked.test e * wick a X = takeOut a X e •
      ∑ f ∈ e.powerset, wt a (e \ f) • wick a ((X \ e) ∪ f) := by
  rw [separate,Quint.expand a e,Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun f hf => ?_
  rw [smul_mul_assoc,mul_comm]
  congr 1
  funext F
  rw [Pi.mul_apply,wick,wick,wick,prod_union (sdiff_disjoint.mono_right (mem_powerset.mp hf))]

lemma wt_unit (a : Coin) (Z : V) : wt a Z ≤ 1 :=
  unit_product (fun i => ⟨a.pos i,a.bound i⟩) _

lemma wt_shrink (a : Coin) (hx : X ⊆ Y) : wt a Y ≤ wt a X := by
  have hh : wt a (Y \ X) * wt a X = wt a Y := prod_sdiff hx
  rw [← hh]
  exact mul_le_of_le_one_left (wt_pos a X) (wt_unit a _)

lemma combine (a : Coin) (X Y : V) : wt a X * wt a Y ≤ wt a (X ∪ Y) := by
  rw [wt_tail]
  exact mul_le_mul_of_nonneg_left (wt_shrink a sdiff_subset) (wt_pos a X)

def ink (a : Coin) (R : ℕ) (S e X Y : V) :=
  Mosaic.E a R S (Marked.test e * wick a X * wick a Y)

lemma ink_sym (a : Coin) (R S e X Y) : ink a R S e X Y = ink a R S e Y X := by
  rw [ink,ink,mul_right_comm]

lemma ink_eq (a : Coin) (R S e X Y) : ink a R S e X Y =
    takeOut a X e * ∑ f ∈ e.powerset, wt a (e \ f) * matrix a R S ((X \ e) ∪ f) Y := by
  rw [ink,enter,smul_mul_assoc,Finset.sum_mul,map_smul,smul_eq_mul,map_sum]
  simp only [smul_mul_assoc,map_smul,smul_eq_mul,matrix]

def short (N : ℕ) := (range N).powerset.filter fun X => X.card ≤ 5

lemma short_iff : X ∈ short N ↔ X ⊆ range N ∧ X.card ≤ 5 := by simp [short]

lemma short_sub (N) : short N ⊆ six N :=
  fun _ hx => small_iff.mpr ⟨(short_iff.mp hx).1,(short_iff.mp hx).2.trans (by decide)⟩

lemma chip_in (hx : X ∈ short N) (hs : range N ⊆ S) (he : e ⊆ S) (hf : f ⊆ e) :
    (X \ e) ∪ f ⊆ S := union_subset (sdiff_subset.trans ((short_iff.mp hx).1.trans hs))
      (hf.trans he)

lemma chip_card (hx : X ∈ short N) (hc : Chip n e) (hf : f ⊆ e) :
    ((X \ e) ∪ f).card ≤ 7 := (card_union_le _ _).trans (Nat.add_le_add
      ((card_le_card sdiff_subset).trans (short_iff.mp hx).2) ((card_le_card hf).trans hc.small))

lemma ink_links (hr : 12 ≤ R) (hs : range N ⊆ S) (hc : Chip n e) (he : e ⊆ S)
    (hx : X ∈ short N) (hy : Y ∈ short N) (hu : ink a R S e X Y ≠ 0) :
    Linked (X ∪ e) (Y ∪ e) := by
  rw [ink_eq] at hu
  obtain ⟨f,hf,hh⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hu)
  have hf := mem_powerset.mp hf
  have hm := right_ne_zero_of_mul hh
  rw [row a (chip_in hx hs he hf) ((short_iff.mp hy).1.trans hs)
    ((card_union_le _ _).trans ((Nat.add_le_add (chip_card hx hc hf)
      (short_iff.mp hy).2).trans hr))] at hm
  obtain ⟨J,hj,hv⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hm)
  intro i hi
  rw [diff] at hi
  have hi' : i ∈ ((X \ e) ∪ f ∪ Y) \ J := by
    refine mem_sdiff.mpr ⟨mem_union_right _ (mem_sdiff.mp hi).1,fun hs => ?_⟩
    exact (mem_sdiff.mp hi).2 (union_subset_union sdiff_subset hf
      (mem_inter.mp (mem_powerset.mp hj hs)).1)
  obtain ⟨U,hu,h1,h2,m,h3⟩ := signed_cover (right_ne_zero_of_mul hv) i hi'
  exact ⟨U,m,h1,hu.trans (sdiff_subset.trans (union_subset_union
    (union_subset_union sdiff_subset hf) subset_union_left)),h3,h2⟩

end Erdos749.Moment.Halo
