import Erdos749.GroveDips

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! There is no positive universal divergence rate for *upper* density
one, even with growth arbitrarily close to square root at every cutoff.
The distinction between the two natural densities is essential. -/

variable {G : ℕ → ℕ} {A : Set ℕ}

lemma Returns.frequent (h : Returns A 2 u) : ∃ᶠ a in atTop, Run A a u := by
  apply frequently_atTop.mpr
  intro i
  obtain ⟨n,hn,a,_,hl,hc⟩ := frequently_atTop.mp (Eventually.frequently h) (2*i)
  exact ⟨a,by omega,hc⟩

lemma all_upper (h : ∀ u, Returns A 2 u) : (A+A).upperDensity = 1 := by
  apply le_antisymm
  · apply limsup_le_of_le (isCoboundedUnder_le_of_le atTop
      (x:=(0:ℝ)) (f:=fun t => (A+A).partialDensity Set.univ t)
      (fun i => by rw [partial_eq,preCount]; positivity))
    exact Eventually.of_forall (partial_le_one _)
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨u,hu⟩ := exists_nat_gt (3/ε)
  have he := (div_lt_iff₀ hε).mp hu
  have hh := one_upper (h u).frequent
  refine le_trans ?_ (add_le_add_left hh ε)
  rw [← sub_le_iff_le_add,le_div_iff₀ (by positivity)]
  nlinarith

lemma all_size (h : ∀ r, Returns A r 61) (d : ℕ) :
    ∀ᶠ N in atTop, N^d ≤ (box A N).card^(2*d+1) := by
  let r := 6*d+3
  filter_upwards [(h r).size le_rfl,eventually_gt_atTop 0] with N hn hp
  have he : r ≤ 2^r := Nat.lt_two_pow_self.le
  have hc : d*(2*2^r) ≤ (2^r-3)*(2*d+1) := by
    have h₁ : 6*d+3 ≤ 2^r := he
    rw [Nat.sub_mul]
    apply Nat.le_sub_of_add_le
    nlinarith
  apply (Nat.pow_le_pow_iff_left (by positivity : 2*2^r ≠ 0)).mp
  rw [← pow_mul,← pow_mul,mul_comm (2*d+1),pow_mul _ (2*2^r)]
  refine le_trans ?_ (Nat.pow_le_pow_left hn (2*d+1))
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hp hc

/-- All conclusions refer to the same set. The requested cap holds even
at initial targets; no monotonicity of G is needed. -/
theorem slow (hg : Tendsto G atTop atTop) :
    ∃ (A : Set ℕ) (f : ℕ → ℕ),
      (∀ t, sumRep A t ≤ G t) ∧ (A+A).upperDensity = 1 ∧ (A+A).lowerDensity = 0 ∧
      (∀ d : ℕ, ∀ᶠ N in atTop, N^d ≤ (box A N).card^(2*d+1)) ∧
      (∀ r u, Returns A r u) ∧ Monotone f ∧ Tendsto f atTop atTop ∧ Adaptive A f := by
  obtain ⟨K,_,hk⟩ := gauge
  obtain ⟨A,hc,h,hz⟩ := hk G
  have hf := fund_grows K hg
  have ha := adaptive (fund_mono K G) hf (fund_small K G) h
  have hr := ha.returns hf
  exact ⟨A,_,hc,all_upper (hr 2),hz.lower (fund_mono K G) (fund_small K G),
    all_size (fun r => hr r 61),hr,fund_mono K G,hf,ha⟩

end Erdos749.Grove
