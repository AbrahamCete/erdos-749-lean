import Erdos749.TwinBaseBudget

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade.TwinBase

/-! Erase all repeated auxiliary links on primary-active bands, but
only triple links elsewhere. Then cut a common sphere at each scale. -/

variable {k l p : ℕ} {s : State} {R : Row p} (d : Level) (c : Clock)

def marks (R : Row p) (k l : ℕ) :=
  if d.c.Active k l then c.trouble R k l else hot c R k l

def Calm (k l : ℕ) (R : Row p) :=
  (marks d c R k l).card ≤ 2^((c.e-5)*k)

def cuts (s : State) (R : Row p) (k : ℕ) :=
  (Ico s.L k).biUnion fun l => (marks d c R k l).image Prod.fst

def core (s : State) (R : Row p) (k : ℕ) := c.words k \ cuts d c s R k

lemma core_size (he : 5 ≤ c.e) (hl : c.start ≤ s.L) (hk : Period s k)
    (hq : ∀ k l, Mixed s k l → Calm d c k l R) :
    2^((c.e-3)*k) ≤ (core d c s R k).card := by
  have hm := hl.trans hk.1
  have hk' : 1 ≤ k := by unfold Clock.start Tagged.Scheme.start at hm; omega
  have hc : (cuts d c s R k).card ≤ 2^((c.e-4)*k) := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _l ∈ Ico s.L k, 2^((c.e-5)*k) := sum_le_sum fun l hh =>
        card_image_le.trans (hq k l ⟨(mem_Ico.mp hh).1,(mem_Ico.mp hh).2,hk.2⟩)
      _ ≤ 2^k * 2^((c.e-5)*k) := by
        rw [sum_const,smul_eq_mul,Nat.card_Ico]
        exact Nat.mul_le_mul_right _ ((Nat.sub_le _ _).trans (Nat.lt_two_pow_self).le)
      _ = _ := by
        rw [← pow_add]
        congr 1
        rw [Nat.sub_mul,Nat.sub_mul]
        have := Nat.mul_le_mul_right k he
        omega
  have h₁ : 2^((c.e-4)*k) ≤ 2^((c.e-3)*k) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))
  have h₂ : 2^((c.e-3)*k) * 2 ≤ (c.words k).card := by
    rw [c.size hm,Clock.supply,← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.sub_mul,Nat.sub_mul]
    have := Nat.mul_le_mul_right k he
    omega
  unfold core
  have := card_le_card_sdiff_add_card (s := c.words k) (t := cuts d c s R k)
  omega

lemma radius_lt {u : Word} (hl : 4*c.h+16 ≤ k) (hu : Short k (2^c.h) u) :
    radius k u < 2^k := by
  have hh : k ≤ 2^(k/2) := by
    have hg : k/2-2 < 2^(k/2-2) := Nat.lt_two_pow_self
    rw [show k/2 = k/2-2+2 by omega, pow_add]
    omega
  calc
    _ ≤ ∑ _i ∈ range k, (2^c.h)^2 :=
      sum_le_sum fun i hi => Nat.pow_le_pow_left (hu.1 i (mem_range.mp hi)).le _
    _ ≤ 2^(k/2) * (2^c.h)^2 := by
      rw [sum_const,card_range,smul_eq_mul]
      exact Nat.mul_le_mul_right _ hh
    _ < _ := by
      rw [← pow_mul,← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

lemma round (he : 5 ≤ c.e) (hl : c.start ≤ s.L) (hd : 4*c.h+16 ≤ s.L)
    (hk : Period s k) (hq : ∀ k l, Mixed s k l → Calm d c k l R) :
    ∃ Z ⊆ core d c s R k, 2^((c.e-4)*k) ≤ Z.card ∧
      ∀ u ∈ Z, ∀ v ∈ Z, radius k u = radius k v := by
  have hm : (range (2^k)).card * 2^((c.e-4)*k) ≤ (core d c s R k).card := by
    apply le_trans _ (core_size d c he hl hk hq)
    rw [card_range,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.sub_mul,Nat.sub_mul]
    have := Nat.mul_le_mul_right k he
    omega
  have hh : ∀ u ∈ core d c s R k, radius k u ∈ range (2^k) :=
    fun u hu => mem_range.mpr (radius_lt c (hd.trans hk.1) (c.small _ u (mem_sdiff.mp hu).1))
  have ht : (range (2^k)).Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
  obtain ⟨v,_,hv⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to hh ht hm
  exact ⟨_,filter_subset _ _,hv,fun _ ha _ hb =>
    (mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm⟩

end Erdos749.Cascade.TwinBase
