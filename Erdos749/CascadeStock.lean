import Erdos749.CascadeBottom

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! The invariant passed between levels. The weight is truncated at
the first forbidden group size. The last condition is conditioned on
a particular lower label, not averaged over them all. -/

variable {p k l g Z : ℕ} {R : Row p} {X Y : Book} {x : Link}

def num (R : Row p) (S : Finset Link) (k l : ℕ) (x : Link) :=
  (fibre R k l S x).card
def pairs (X : Book) (k l : ℕ) := X k ×ˢ X l
def freq (R : Row p) (X : Book) (k l : ℕ) := num R (pairs X k l) k l
def weight (g Z n : ℕ) := Z^(min g (n-1))
def mass (R : Row p) (X : Book) (g Z k l : ℕ) (x : Link) :=
  weight g Z (freq R X k l x)
def power (w : Price) (k l : ℕ) := 2^(w k l)

lemma weight_le {a b : ℕ} (hZ : 0 < Z) (h : a ≤ b) :
    weight g Z a ≤ weight g Z b :=
  Nat.pow_le_pow_right hZ (min_le_min_left _ (Nat.sub_le_sub_right h _))

lemma freq_sub (hu : X k ⊆ Y k) (hv : X l ⊆ Y l) :
    freq R X k l x ≤ freq R Y k l x :=
  card_le_card (filter_subset_filter _ (product_subset_product hu hv))

lemma power_pos (w : Price) (k l) : 0 < power w k l := by
  unfold power; positivity

structure State where
  L : ℕ
  N : ℕ
  g : ℕ
  w : Price

def Period (s : State) (k : ℕ) := s.L ≤ k ∧ k ≤ s.N
def Mixed (s : State) (k l : ℕ) := s.L ≤ l ∧ l < k ∧ k ≤ s.N

lemma Mixed.left {s : State} (h : Mixed s k l) : Period s k := ⟨h.1.trans h.2.1.le,h.2.2⟩
lemma Mixed.right {s : State} (h : Mixed s k l) : Period s l := ⟨h.1,h.2.1.le.trans h.2.2⟩

structure Stock (s : State) (R : Row p) (X : Book) (e b loss toll cap : ℕ) : Prop where
  small : ∀ k, Period s k → Small k b (X k)
  size : ∀ k, Period s k → 2^((e-loss)*k) ≤ (X k).card
  upper : ∀ k, Period s k → (X k).card ≤ 2^(e*k)
  diag : ∀ k, Period s k → ∀ x ∈ pairs X k k, freq R X k k x ≤ cap
  mixed : ∀ k l, Mixed s k l → ∀ x ∈ pairs X k l, freq R X k l x ≤ s.g
  cost : ∀ k l, Mixed s k l → ∀ v ∈ X l,
    (∑ u ∈ X k, mass R X s.g (power s.w k l) k l (u,v)) ≤ 2^((e+toll)*k)

variable {s : State} {e b loss toll cap : ℕ}

lemma Stock.full (h : Stock s R X e b loss toll cap) (hkl : Mixed s k l) :
    (∑ x ∈ pairs X k l, mass R X s.g (power s.w k l) k l x) ≤ 2^(e*(k+l)+toll*k) := by
  rw [pairs,sum_product,sum_comm]
  calc
    _ ≤ ∑ _v ∈ X l, 2^((e+toll)*k) := sum_le_sum (h.cost k l hkl)
    _ ≤ 2^(e*l)*2^((e+toll)*k) := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (h.upper _ hkl.right)
    _ = _ := by rw [← pow_add]; congr 1; ring

namespace Clock
variable (c : Clock)

def cuts (s : State) (R : Row p) (k : ℕ) :=
  (Ico s.L k).biUnion fun l => (c.trouble R k l).image Prod.fst

def bottom (s : State) (R : Row p) (k : ℕ) := c.words k \ c.cuts s R k

lemma bottom_sub (s : State) (R : Row p) (k) : c.bottom s R k ⊆ c.words k := sdiff_subset

lemma bottom_one (hkl : Mixed s k l) (hx : x ∈ pairs (c.bottom s R) k l) :
    freq R (c.bottom s R) k l x ≤ 1 := by
  have hh : pairs (c.bottom s R) k l ⊆ c.words k ×ˢ c.words l :=
    product_subset_product (c.bottom_sub _ _ _) (c.bottom_sub _ _ _)
  apply card_le_one.mpr
  have h (y) (hy : y ∈ fibre R k l (pairs (c.bottom s R) k l) x) : x = y := by
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    by_contra hn
    have ht : x ∈ c.trouble R k l :=
      mem_filter.mpr ⟨hh hx,y,hh hy,he,hn⟩
    exact (mem_sdiff.mp (mem_product.mp hx).1).2
      (mem_biUnion.mpr ⟨l,mem_Ico.mpr ⟨hkl.1,hkl.2.1⟩,mem_image.mpr ⟨x,ht,rfl⟩⟩)
  exact fun y hy z hz => (h y hy).symm.trans (h z hz)

lemma bottom_size (he : 5 ≤ c.e) (hl : c.start ≤ s.L) (hk : Period s k)
    (hq : ∀ k l, Mixed s k l → c.Quiet k l R) :
    2^((c.e-3)*k) ≤ (c.bottom s R k).card := by
  have hm := hl.trans hk.1
  have hk' : 1 ≤ k := by unfold start Tagged.Scheme.start at hm; omega
  have hc : (c.cuts s R k).card ≤ 2^((c.e-4)*k) := by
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
    rw [c.size hm,supply,← pow_succ]
    apply Nat.pow_le_pow_right (by decide)
    rw [Nat.sub_mul,Nat.sub_mul]
    have := Nat.mul_le_mul_right k he
    omega
  unfold bottom
  have := card_le_card_sdiff_add_card (s := c.words k) (t := c.cuts s R k)
  omega

end Clock

end Erdos749.Cascade
