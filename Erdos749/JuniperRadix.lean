import Erdos749.JuniperSeed

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Juniper
open Cedar

variable {a b c d e f g h i j k l m n p q r s t u v w x y z R H L N M : ℕ}

/-! A large, smooth radix with uniformly short representatives of
all residue classes. The radix is selected, not prescribed. -/

variable {S T I : Finset ℕ}

lemma area (hj : 17 ≤ j) (hr : j+1 ≤ r)
    (h : r^(15*r^j) ≤ (2*r^4)^(2*r^j)*((r^(j+1))^(r^4+1))^k) :
    r^(j-5) < k := by
  have hp : 1 < r := by omega
  have ha : 2*r^4 ≤ r^5 := by rw [pow_succ' r 4]; exact Nat.mul_le_mul_right _ (by omega)
  have hc : r^4+1 ≤ 2*r^4 := by have := Nat.one_le_pow 4 r (by omega);omega
  have hd : (j+1)*(r^4+1) ≤ 2*r^5 := (Nat.mul_le_mul hr hc).trans_eq (by ring)
  by_contra! hn
  have hu := h.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _))
  rw [←pow_mul,←pow_mul,←pow_mul,←pow_add] at hu
  have hv := (Nat.pow_le_pow_iff_right hp).mp hu
  have he : (j+1)*(r^4+1)*k ≤ 2*r^j :=
    (Nat.mul_le_mul hd hn).trans_eq (by rw [mul_assoc,←pow_add,Nat.add_sub_of_le (by omega)])
  rw [mul_assoc (j+1)] at he
  have h0 : 0 < r^j := by positivity
  omega

lemma values (hj : 17 ≤ j) (hr : j+1 ≤ r)
    (ht : T.card = 2*r^j) (hp : ∀ p ∈ T, p.Prime ∧ r^j < p ∧ p ≤ r^(j+1))
    (hs : r^(15*r^j) ≤ (tails (base T) S).card) :
    ∃ I ⊆ T, r^(j-5) < I.card ∧
      ∀ a : ℕ, ∃ n ∈ rise S (j+1), n ≡ a [MOD base I] := by
  have hr' : 8 ≤ r := by omega
  have hn : S.Nonempty := by
    have hh := card_pos.mp ((by positivity : 0 < r^(15*r^j)).trans_le hs)
    exact image_nonempty.mp hh
  have hd : r^4 ≤ r^j := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨I,hi,W,hw,hv,hu⟩ := alphabet (d:=r^4) (L:=r^(j+1)) (by positivity) hn
    (T:=T) fun p hh => ⟨(hp p hh).1,hd.trans (hp p hh).2.1.le,(hp p hh).2.2⟩
  rw [ht] at hu
  refine ⟨I,hi,area hj hr (hs.trans hu),fun a => ?_⟩
  have hm (p) (hh : p ∈ I) : (a:ZMod p) ∈ rise (W p) (j+1) := by
    have : Fact p.Prime := ⟨(hp p (hi hh)).1⟩
    rw [germinate hr' (hv _ hh).ge (hp _ (hi hh)).2.2]
    exact mem_univ _
  obtain ⟨n,hk,hl⟩ := hw.rise (j+1) (fun p => (a:ZMod p)) hm
  exact ⟨n,hk,base_eq (fun p hh => (hp _ (hi hh)).1) hl⟩

structure Radix (L t b m M : ℕ) : Prop where
  smooth : Smooth L M
  gain : 2^t ≤ M
  take : ∀ a, ∃ n ≤ 2^m, Short L b n ∧ n ≡ a [MOD M]

lemma length_room (hj : 17 ≤ j) (hr : j+16 ≤ r) (ht : 4^(j+1) ≤ r) :
    ((j+16)*r*r^j+3)*4^(j+1) ≤ r^(j+4) := by
  have hp : 8 ≤ r := by omega
  have hh : (j+16)*r*r^j ≤ r^(j+2) :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right r hr)).trans_eq (by ring)
  have hw : r^(j+2)+3 ≤ r^(j+3) := by
    have hi : 8 ≤ r^(j+2) := hp.trans (Nat.le_self_pow (by omega) _)
    rw [pow_succ r (j+2)]
    nlinarith
  exact (Nat.mul_le_mul (by omega : (j+16)*r*r^j+3 ≤ r^(j+3)) ht).trans_eq
    (pow_succ r (j+3)).symm

theorem radix (hj : 17 ≤ j) :
    ∀ᶠ r : ℕ in atTop, ∃ M, Radix (r^(j+16)) (r^(j-5)) r (r^(j+4)) M := by
  filter_upwards [orchard hj,eventually_ge_atTop (j+16),eventually_ge_atTop (4^(j+1)),
    eventually_ge_atTop (toll (j+1))] with r h hr ht hw
  obtain ⟨T,S,hT,hp,hc,hs⟩ := h
  obtain ⟨I,hi,hk,hm⟩ := values hj (by omega) hT hp hs
  refine ⟨base I,Smooth.prod I id (fun p hh =>
    Smooth.single (hp _ (hi hh)).1.two_le ((hp _ (hi hh)).2.2.trans
      (Nat.pow_le_pow_right (by omega) (by omega)))),?_,?_⟩
  · apply (Nat.pow_le_pow_right (by decide : 0 < 2) hk.le).trans
    rw [← prod_const]
    exact prod_le_prod fun _ hh => (hp _ (hi hh)).1.two_le
  intro a
  obtain ⟨n,hn,he⟩ := hm a
  obtain ⟨hu,hv⟩ := inflated hc _ n hn
  exact ⟨n,hv.trans (Nat.pow_le_pow_right (by decide) (length_room hj hr ht)),hu.pad hw,he⟩

end Erdos749.Juniper
