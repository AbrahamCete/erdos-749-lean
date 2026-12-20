import Erdos749.MosaicInfluence

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

open Quint
variable {X Y S T A U : V} {n i j m R : ℕ} {a : Coin} {δ ε : ℝ}

lemma wick_read (a : Coin) (X : V) :
    wick a X = ∑ Y ∈ X.powerset, ((-1:ℝ)^(X.card+Y.card)*wt a (X \ Y)) • Marked.test Y := by
  ext F
  have he (Y) : Marked.test Y F = ∏ i ∈ Y, bit F i := by
    by_cases h : Y ⊆ F
    · rw [Marked.test,ite_eq_left h]
      exact (prod_eq_one fun i hi => by rw [bit,ite_eq_left (h hi)]).symm
    · obtain ⟨i,hi,hu⟩ := not_subset.mp h
      rw [Marked.test,ite_eq_right h,prod_eq_zero hi (by simp [bit,hu])]
  rw [wick,show (fun i => bit F i - a.p i) = (fun i => bit F i + -a.p i) by rfl,
    prod_add,Finset.sum_apply]
  refine sum_congr rfl fun Y hy => ?_
  have h := mem_powerset.mp hy
  have hh : X.card+Y.card = (X \ Y).card + 2*Y.card := by
    rw [card_sdiff_of_subset h];have := card_le_card h;omega
  rw [Pi.smul_apply,smul_eq_mul,he,prod_neg,wt,hh,pow_add,pow_mul]
  norm_num
  ring

lemma centre (a : Coin) (hx : X ⊆ S) (hc : X.card ≤ R) :
    E a R S (wick a X) = wt a X * signed X := by
  rw [wick_read,map_sum,signed,Finset.mul_sum]
  refine sum_congr rfl fun Y hy => ?_
  have h := mem_powerset.mp hy
  rw [map_smul,smul_eq_mul,read a (h.trans hx),kernel,
    ite_eq_left ((card_le_card h).trans hc),← show wt a (X \ Y) * wt a Y = wt a X from
      prod_sdiff h]
  ring

lemma signed_small (hx : X.card ≤ 8) : signed X = Quint.coeff X := by
  let a : Coin := ⟨fun _ => 1,fun _ => zero_le_one,fun _ => le_rfl⟩
  have he : E a 10 X (wick a X) = psi a X (wick a X) := by
    rw [wick_read,map_sum,map_sum]
    refine sum_congr rfl fun Y hy => ?_
    have h := mem_powerset.mp hy
    have hc := (card_le_card h).trans hx
    rw [map_smul,map_smul,read a h,same a (by decide : 8 ≤ 10) hc,inherit_test a _ hc,Octa.read a h]
  rw [centre a (subset_refl _) (by omega),Quint.centre a (subset_refl _) (by omega),
    adjusted,fine_small (by omega : X.card < 10)] at he
  simpa only [wt,a,prod_const_one,one_mul,add_zero] using he

def premium (X : V) := signed X - Quint.coeff X

lemma premium_cover (h : premium X ≠ 0) : 9 ≤ X.card ∧ cover X := by
  have hx : 9 ≤ X.card := by
    by_contra! h₁
    exact h (sub_eq_zero.mpr (signed_small (by omega)))
  refine ⟨hx,?_⟩
  by_cases he : signed X = 0
  · have hb : bump X ≠ 0 := by
      intro g
      exact h (by rw [premium,he,Quint.coeff,g,ite_eq_right (card_pos.mp (by omega : 0 < X.card)).ne_empty];ring)
    exact fun i hi => ⟨X,subset_refl _,hi,(bump_mem hb).1,(bump_mem hb).2.2⟩
  exact signed_cover he

lemma premium_bound (h : X.card ≤ 10) : |premium X| ≤ 1100000 := by
  by_cases hn : X = ∅
  · rw [premium,signed_small (by simp [hn]),sub_self,abs_zero];norm_num
  rw [premium,Quint.coeff,ite_eq_right hn,zero_add]
  exact (abs_sub _ _).trans (by linarith [bump_bound X,signed_bound h])

end Erdos749.Moment.Mosaic
