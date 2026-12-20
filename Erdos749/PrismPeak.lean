import Erdos749.PrismWindow

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Prism

variable {p R n H c x : ℕ} [Fact p.Prime] {m : ZMod p}

lemma tall (hx : x ∈ band R H) (a : ZMod p) (hc : c ≤ 1) (u : ℕ) :
    coarse p R (2*(glue R a x+R*p*u)+c) false = 2*a ∧
    R-2*H ≤ (choices R (2*(glue R a x+R*p*u)+c) false).card := by
  obtain ⟨hl,hu⟩ := central_digit hx a hc
  have hh : x < R := mem_range.mp (band_sub _ _ hx)
  have hR : 0 < R := by omega
  rw [show 2*(glue R a x+R*p*u)+c=2*glue R a x+c+R*(p*(2*u)) by ring]
  constructor
  · rw [coarse,Nat.add_mul_div_left _ _ hR]
    simpa [coarse] using hl
  simp only [choices,Nat.add_mul_mod_self_left] at hu ⊢
  omega

def rest : Triple Bool := (false,false,false)

lemma peak {a : Cell p} (ha : a ∈ cells p (band R H)) (hp : 7 < p)
    (hm : ¬ IsSquare m) (hc : c ≤ 1) :
    let t := read3 (R*p) (2*paint R m a+c)
    (valid R m t rest).card ≤ 1 ∧ (R-2*H)^3 ≤ (tray R t rest).card := by
  simp only [cells,mem_product] at ha
  have h₁ := glue_lt a.1.1 (mem_range.mp (band_sub _ _ ha.2.1))
  have h₂ := glue_lt a.1.2 (mem_range.mp (band_sub _ _ ha.2.2.1))
  let x := glue R a.1.1 a.2.1
  let y := glue R a.1.2 a.2.2.1
  let z := glue R (form m a.1) a.2.2.2
  let b := R*p
  let C := (x+x+c)/b
  have hC : C ≤ 1 := carry h₁ h₁ hc
  have hD := carry h₂ h₂ hC
  obtain ⟨hh,hx⟩ := tall ha.2.1 a.1.1 hc (y+b*z)
  obtain ⟨hi,hy⟩ := tall ha.2.2.1 a.1.2 hC z
  obtain ⟨hj,hz⟩ := tall ha.2.2.2 (form m a.1) hD 0
  rw [mul_zero,add_zero] at hj hz
  dsimp only [read3,paint,cast3,valid,score,rest,tray]
  rw [split_target h₁,split_target h₂,hh,hi,hj]
  refine ⟨double_small hp hm a.1,?_⟩
  rw [card_product,card_product,pow_succ',sq]
  exact Nat.mul_le_mul hx (Nat.mul_le_mul hy hz)

def price (p R : ℕ) := (p+2)*(R+1)^3
def drop (p R H : ℕ) := p*(R-2*H)^3

lemma upper (hp : 7 < p) (hm : ¬ IsSquare m) (hR : 0 < R) (n) :
    (wide (area (R*p)) (panel R m (range R)) n).card ≤ price p R := by
  refine (panel_upper R m n).trans ?_
  unfold price
  rw [← trays hR (read3 (R*p) n),Finset.mul_sum]
  exact sum_le_sum fun _ _ => Nat.mul_le_mul_right _ (patch_small hp hm _ _)

lemma lower (hp : 7 < p) (hm : ¬ IsSquare m) (hR : 0 < R)
    {i : ℕ} (hi : i ∈ panel R m (band R H)) (hc : c ≤ 1) :
    (wide (area (R*p)) (panel R m (range R)) (2*i+c)).card + drop p R H ≤ price p R := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  let t := read3 (R*p) (2*paint R m a+c)
  obtain ⟨hv,ht⟩ := peak ha hp hm hc
  refine (Nat.add_le_add_right (panel_upper _ _ _) _).trans ?_
  unfold price
  rw [← trays hR t,Finset.mul_sum]
  have hs : ∑ d, (if d = rest then drop p R H else 0) = drop p R H := by simp
  rw [← hs,← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  by_cases hd : d = rest
  · subst d
    rw [ite_eq_left rfl]
    have h₁ : (valid R m t rest).card * (tray R t rest).card ≤ (tray R t rest).card :=
      (Nat.mul_le_mul_right _ hv).trans_eq (one_mul _)
    have h₂ : drop p R H ≤ p*(tray R t rest).card := Nat.mul_le_mul_left _ ht
    change (valid R m t rest).card * (tray R t rest).card + drop p R H ≤
      (p+2) * (tray R t rest).card
    rw [add_mul]
    omega
  rw [ite_eq_right hd,add_zero]
  exact Nat.mul_le_mul_right _ (patch_small hp hm _ _)

end Erdos749.Moment.Prism
