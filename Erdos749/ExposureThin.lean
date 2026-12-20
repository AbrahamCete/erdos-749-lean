import Erdos749.ExposureAggregate

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! Binomial thinning places a feasible scalar law in the relative
interior needed for a lift, at the price of an arbitrarily small
probability of zero. The top positive atom must be at least k+1. -/

variable {k g : ℕ} {u p : ℝ} {w : ℕ → ℝ}

lemma mean_gt (hk : 2 ≤ k) (h : Law k g u w) : 1 < u := by
  have hh (i : ℕ) (hi : i ∈ range g) :
      w i * fall 2 (i+1) ≤ (g:ℝ)*(w i*fall 1 (i+1) - w i) := by
    have hi' : (i:ℝ)+1 ≤ g := by exact_mod_cast (show i+1 ≤ g from mem_range.mp hi)
    have hw := h.pos i hi
    rw [fall_step,fall_step 0]
    simp [fall]
    linarith only [mul_le_mul_of_nonneg_right hi'
      (mul_nonneg hw (Nat.cast_nonneg i : (0:ℝ) ≤ i))]
  have he := sum_le_sum hh
  rw [← Finset.mul_sum,sum_sub_distrib,h.moment 1 (by omega),h.mass,h.moment 2 hk,pow_one] at he
  by_contra! h₁
  have hx : u^2 ≤ 0 := he.trans
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr h₁))
  have hz : u = 0 := by nlinarith
  have hg : 0 < (g:ℝ) := by
    by_contra! hn
    have : g = 0 := by exact_mod_cast le_antisymm hn (Nat.cast_nonneg _)
    simpa [this] using h.mass
  rw [hz] at he
  linarith

lemma large_atom (hk : 2 ≤ k) (h : Law k g u w) :
    ∃ i ∈ range g, k ≤ i ∧ 0 < w i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hu := mean_gt hk h
  by_contra! hn
  have he (i) (hi : i ∈ range g) :
      w i*fall (j+1) (i+1) ≤ w i*fall j (i+1) := by
    by_cases ht : j+1 ≤ i
    · rw [le_antisymm (hn i hi ht) (h.pos _ hi),zero_mul,zero_mul]
    rw [fall_succ]
    have hi' : (i:ℝ)+1-j ≤ 1 := by
      have hh : (i:ℝ) ≤ j := by exact_mod_cast (show i ≤ j by omega)
      linarith
    have hp : 0 ≤ fall j (i+1) := Nat.cast_nonneg _
    apply mul_le_mul_of_nonneg_left _ (h.pos _ hi)
    rw [Nat.cast_add,Nat.cast_one]
    nlinarith
  have hs := sum_le_sum he
  rw [h.moment _ le_rfl,h.moment _ (by omega),pow_succ] at hs
  have hu' : 0 < u := by linarith
  exact (not_lt_of_ge hs) (lt_mul_of_one_lt_right (pow_pos hu' _) hu)

def bin (hp : p ∈ Set.Ioo (0:ℝ) 1) (i : ℕ) :=
  (Draw.coin (flat p ⟨hp.1.le,hp.2.le⟩) (range i)).map card

lemma bin_on (hp : p ∈ Set.Ioo (0:ℝ) 1) (i : ℕ) : (bin hp i).On (· ≤ i) :=
  (Draw.on_coin _ _).map fun _ h => (card_le_card h).trans_eq (card_range _)

def atom (j i : ℕ) : ℝ := if i = j then 1 else 0

lemma bin_pos (hp : p ∈ Set.Ioo (0:ℝ) 1) {i j : ℕ} (hj : j ≤ i) :
    0 < (bin hp i).E (atom j) := by
  unfold bin
  rw [Draw.map_E,Draw.coin_E,Coin.E]
  apply sum_pos'
  · intro F _
    exact mul_nonneg (Coin.wt_pos _ _ _) (by unfold atom; split <;> norm_num)
  refine ⟨range j,mem_powerset.mpr (range_mono hj),?_⟩
  simp only [atom,card_range,ite_true,mul_one,Coin.wt,flat]
  exact mul_pos (prod_pos fun _ _ => hp.1) (prod_pos fun _ _ => sub_pos.mpr hp.2)

lemma bin_miss (hp : p ∈ Set.Ioo (0:ℝ) 1) (i : ℕ) :
    (bin hp (i+1)).E (atom 0) ≤ 1-p := by
  unfold bin
  rw [Draw.map_E,Draw.coin_E,Coin.E]
  simp [atom,Coin.wt,flat]
  exact pow_le_of_le_one (sub_nonneg.mpr hp.2.le) (sub_le_self _ hp.1.le) (by omega)

lemma bin_fall (hp : p ∈ Set.Ioo (0:ℝ) 1) (i j : ℕ) :
    (bin hp i).E (fall j) = fall j i * p^j := by
  let a := flat p ⟨hp.1.le,hp.2.le⟩
  let v := Draw.coin a (range i)
  have he (F : Bits) (hF : F ⊆ range i) :
      fall j F.card = (j.factorial:ℝ)*∑ A ∈ powersetCard j (range i), query A F :=
    Marked.fall_eq hF j
  unfold bin
  rw [Draw.map_E,(Draw.on_coin a (range i)).congr he,Draw.scale,Draw.sum_E]
  have hc (A) (hA : A ∈ powersetCard j (range i)) : v.E (query A) = p^j := by
    obtain ⟨hs,he⟩ := mem_powersetCard.mp hA
    rw [coin_match j a (range i) _ hs he.le]
    simp [a,flat,he]
  rw [sum_congr rfl hc,sum_const,nsmul_eq_mul,C_card,card_range,← mul_assoc,fall_C]

structure Spread (k g : ℕ) (u z : ℝ) (w : ℕ → ℝ) : Prop where
  fits : k < g
  zero : 0 ≤ z
  room : z < 1
  nonneg : ∀ i ∈ range g, 0 ≤ w i
  pos : ∀ i ≤ k, 0 < w i
  mass : ∑ i ∈ range g, w i = 1-z
  moment : ∀ j < k, ∑ i ∈ range g, w i * fall (j+1) (i+1) = u^(j+1)

theorem spread (hk : 2 ≤ k) (h : Law k g u w) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    ∃ z ≤ 1-p, ∃ q, Spread k g (u*p) z q := by
  let v := Draw.weighted (range g) w h.pos h.mass
  let D := v.bind fun i => bin hp (i+1)
  have ho : v.On (· ∈ range g) := Draw.on_weighted _ _ _ _ (by simp)
  have hd : D.On (· ∈ range (g+1)) := ho.bind fun i hi =>
    (bin_on hp _).weaken fun x hx => mem_range.mpr (by rw [mem_range] at hi; omega)
  have hm : D.E (atom 0) ≤ 1-p := by
    unfold D
    rw [Draw.bind_E,← v.const (1-p)]
    exact ho.mono fun i _ => bin_miss hp i
  have hn (j) : 0 ≤ D.E (atom j) := by
    apply D.pos
    intro x; unfold atom; split <;> norm_num
  have hr (f : ℕ → ℝ) : ∑ i ∈ range g, D.E (atom (i+1)) * f (i+1) + D.E (atom 0)*f 0 = D.E f := by
    have hh := hd.read (range (g+1)) f
    rw [sum_range_succ'] at hh
    have ho' (j : ℕ) : (fun y => @ite ℝ (y = j) (Classical.propDecidable _) 1 0) = atom j := by
      ext y
      unfold atom
      split_ifs <;> rfl
    simp_rw [ho'] at hh
    exact hh
  obtain ⟨i,hi,hl,hw⟩ := large_atom hk h
  refine ⟨_,hm,fun n => D.E (atom (n+1)),hl.trans_lt (mem_range.mp hi),
    hn _,hm.trans_lt (by linarith only [hp.1]),fun _ _ => hn _,?_,?_,?_⟩
  · intro j hj
    unfold D v
    rw [Draw.bind_E,Draw.weighted_E]
    exact sum_pos' (fun t ht => mul_nonneg (h.pos _ ht)
      ((bin hp _).pos _ (by intro; unfold atom; split <;> norm_num)))
      ⟨i,hi,mul_pos hw (bin_pos hp (by omega))⟩
  · have hh := hr (fun _ => 1)
    simp only [mul_one,D.unit] at hh
    exact eq_sub_of_add_eq hh
  · intro j hj
    have hh := hr (fall (j+1))
    have hz : fall (j+1) 0 = 0 := by simp [fall,Nat.descFactorial]
    rw [hz,mul_zero,add_zero] at hh
    rw [hh]
    unfold D v
    rw [Draw.bind_E,Draw.weighted_E,mul_pow,← h.moment _ hj,Finset.sum_mul]
    exact sum_congr rfl fun _ _ => by rw [bin_fall,mul_assoc]

end Erdos749.Moment.Exposure
