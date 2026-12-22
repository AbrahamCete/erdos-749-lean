import Erdos749.JuniperPrimes

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Juniper
open Cedar

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-! Encode abundant short integers as distinct CRT records. -/

variable {S T E : Finset ℕ}

lemma choose_room (hn : 2*k*m ≤ n) (hk : 0 < k) : m^k ≤ n.choose k := by
  by_cases hm : m=0
  · rw [hm,zero_pow hk.ne'];exact Nat.zero_le _
  have hx : k ≤ k*m := Nat.le_mul_of_pos_right _ (by omega)
  have he : k*m ≤ n+1-k := by rw [mul_assoc] at hn;omega
  have hh := Nat.pow_le_choose (α:=ℝ) k n
  have hu : (0:ℝ) < k.factorial := by positivity
  have hw : (m:ℝ)^k * (k.factorial:ℝ) ≤ ((n+1-k:ℕ):ℝ)^k := by
    exact_mod_cast (show m^k*k.factorial ≤ (n+1-k)^k by
      apply (Nat.mul_le_mul_left _ (Nat.factorial_le_pow k)).trans
      rw [← mul_pow,mul_comm]
      exact Nat.pow_le_pow_left he k)
  exact_mod_cast ((le_div_iff₀ hu).mpr hw).trans hh

def seed (S : Finset ℕ) (u : ℕ) := (S.powersetCard u).image base

lemma seed_card (hs : ∀ p ∈ S, p.Prime) (u : ℕ) :
    (seed S u).card = S.card.choose u := by
  have he : Set.InjOn base ↑(S.powersetCard u) := by
    intro E hE T hT hh
    have hu := congrArg Nat.primeFactors hh
    rw [base,base,Nat.primeFactors_prod (fun p hp => hs _ ((mem_powersetCard.mp hE).1 hp)),
      Nat.primeFactors_prod (fun p hp => hs _ ((mem_powersetCard.mp hT).1 hp))] at hu
    exact hu
  rw [seed,card_image_of_injOn he,card_powersetCard]

lemma seed_cheap (hs : ∀ p ∈ S, p.Prime ∧ p ≤ L)
    (hn : n ∈ seed S u) : Smooth L n ∧ n ≤ L^u := by
  obtain ⟨E,hE,rfl⟩ := mem_image.mp hn
  obtain ⟨ht,hc⟩ := mem_powersetCard.mp hE
  exact ⟨Smooth.prod _ _ (fun p hp =>
    Smooth.single (hs p (ht hp)).1.two_le (hs p (ht hp)).2),
    (prod_le_pow_card _ id _ (fun p hp => (hs _ (ht hp)).2)).trans_eq (by rw [hc])⟩

lemma base_huge (hj : 17 ≤ j) (hr : 2 ≤ r) (ht : T.card = 2*r^j)
    (hp : ∀ p ∈ T, r^j < p) :
    (r^(j+16))^(r^j) < base T := by
  have hw : (r^j)^T.card ≤ base T := by
    rw [← prod_const]
    exact prod_le_prod fun p h => (hp _ h).le
  apply lt_of_lt_of_le _ hw
  rw [ht,← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right (by omega)
  rw [← mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

lemma tallies (hs : ∀ x ∈ S, x < M) : (tails M S).card = S.card := by
  apply card_image_of_injOn
  intro x hx y hy he
  simpa only [Nat.mod_eq_of_lt (hs _ hx),Nat.mod_eq_of_lt (hs _ hy)] using he

theorem orchard (hj : 17 ≤ j) :
    ∀ᶠ r : ℕ in atTop, ∃ T S : Finset ℕ,
      T.card = 2*r^j ∧ (∀ p ∈ T, p.Prime ∧ r^j < p ∧ p ≤ r^(j+1)) ∧
      Cards S (r^(j+16)) 1 ((j+16)*r*r^j) ∧ r^(15*r^j) ≤ (tails (base T) S).card := by
  filter_upwards [batch j,batch (j+15),eventually_ge_atTop 2] with r ht hs hr
  obtain ⟨T,ht,hp⟩ := ht
  obtain ⟨P,hu,hq⟩ := hs
  have hc {n} := seed_cheap (n:=n) (u:=r^j) (S:=P) (L:=r^(j+16)) (fun p hh =>
    ⟨(hq _ hh).1,(hq _ hh).2.2⟩)
  refine ⟨T,seed P (r^j),ht,hp,?_,?_⟩
  · intro n hn
    obtain ⟨hs,he⟩ := hc hn
    refine ⟨single hs,he.trans ?_⟩
    rw [← pow_mul, mul_comm (j+16) r,mul_assoc,pow_mul 2]
    exact Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _
  · have hh := base_huge hj hr ht fun _ h => (hp _ h).2.1
    rw [tallies (fun x hx => (hc hx).2.trans_lt hh),
      seed_card (fun p hh => (hq _ hh).1),hu,pow_mul]
    exact choose_room (by rw [pow_add,mul_assoc]) (by positivity)

end Erdos749.Juniper
