import Erdos749.SplitLottery
import Erdos749.SplitValid

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

open Shear (Table code)
attribute [local irreducible] Plan.erase
variable {k l N n : ℕ} {w : Table} {u v : Link}

def removed (w : Table) (k) := outer.erase w k ∪ (primary.pool k ×ˢ inner.erase w k)
def saved (w : Table) (k) := outer.pool k \ removed w k

def keep (k) := 2^(budget k-15*k)

lemma saved_many (hk : start ≤ k) (hw : outer.fits w k) (hv : inner.fits w k) :
    keep k ≤ (saved w k).card := by
  have ha := (primary.large hk).1
  have hb := (aux.large hk).1
  have hu : 2^(budget k-20*k) ≤ keep k := Nat.pow_le_pow_right (by norm_num) (by omega)
  have he : (removed w k).card ≤ keep k + keep k := by
    refine (card_union_le _ _).trans (Nat.add_le_add (hw.le.trans hu) ?_)
    rw [card_product]
    refine le_trans (Nat.mul_le_mul (primary.pool_size hk) hv.le) ?_
    change 2^bits e k * 2^(bits r k-20*k) ≤ 2^(budget k-15*k)
    rw [← pow_add,budget]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hl : keep k*4 ≤ (outer.pool k).card := by
    apply le_trans _ (outer_spec hk).2.1
    change 2^(budget k-15*k)*2^2 ≤ _
    rw [← pow_add,budget]
    have : 16384 ≤ k := hk
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have ht := card_le_card_sdiff_add_card (s := outer.pool k) (t := removed w k)
  unfold saved
  omega

lemma no_outer {a : Pair} (ha : a ∈ saved w k) : a ∉ outer.erase w k :=
  by
    have hh := (mem_sdiff.mp ha).2
    rw [removed,mem_union] at hh
    intro h
    apply hh
    left
    exact h

lemma no_inner (hk : start ≤ k) {a : Pair} (ha : a ∈ saved w k) : a.2 ∉ inner.erase w k :=
  by
    obtain ⟨he,hh⟩ := mem_sdiff.mp ha
    rw [removed,mem_union,mem_product] at hh
    intro h
    apply hh
    right
    exact ⟨(mem_product.mp (outer_mem hk he)).1,h⟩

def point (w : Table) (k : ℕ) (u : Pair) := code w k (joint k u)

lemma point_inj (hk : start ≤ k) {a d : Pair} (ha : a ∈ saved w k) (hd : d ∈ saved w k)
    (he : point w k a = point w k d) : a = d := by
  apply outer_valid.inject hk _ (mem_sdiff.mp ha).1 _ (mem_sdiff.mp hd).1
  have hx := Shear.low_x (l := k) (le_refl k) (congrArg (· + point w k a) he)
  exact fun i hi => Nat.add_right_cancel (hx i hi)

def seq (w : Table) : Set ℕ := {a | ∃ k ≥ start, ∃ p ∈ saved w k, a = point w k p}

lemma box_lower (hk : start ≤ k) (hw : outer.fits w k) (hv : inner.fits w k)
    (hn : Shear.base k ≤ N) : keep k ≤ (box (seq w) N).card := by
  apply (saved_many hk hw hv).trans
  apply card_le_card_of_injOn (point w k)
  · intro p hp
    exact mem_box.mpr ⟨(Shear.code_lt _ _ _).trans_le hn,k,hk,p,hp,rfl⟩
  · exact fun _ hp _ hq he => point_inj hk hp hq he

def value (w : Table) (k l : ℕ) (u : Link) : Pair := (point w k u.1,point w l u.2)
def weight (w : Table) (k l : ℕ) (u : Link) := point w k u.1 + point w l u.2
def fibre (w : Table) (k l n : ℕ) :=
  (saved w k ×ˢ saved w l).filter fun u => weight w k l u = n

lemma belongs (hu : u ∈ fibre w k l n) : u ∈ outer.links k l := by
  obtain ⟨hp,hq⟩ := mem_product.mp (mem_filter.mp hu).1
  exact mem_product.mpr ⟨(mem_sdiff.mp hp).1,(mem_sdiff.mp hq).1⟩

lemma same (hu : u ∈ fibre w k l n) (hv : v ∈ fibre w k l n) :
    weight w k l u = weight w k l v :=
  (mem_filter.mp hu).2.trans (mem_filter.mp hv).2.symm

lemma mates (hkl : l ≤ k) (hu : u ∈ fibre w k l n) (hv : v ∈ fibre w k l n) :
    v ∈ outer.near k l u := mem_filter.mpr ⟨belongs hv,Shear.low_x hkl (same hu hv)⟩

lemma diff_small (hk : start ≤ k) (hu : u ∈ fibre w k l n) (hv : v ∈ fibre w k l n)
    (h : u ≠ v) : u.2 ≠ v.2 := by
  intro he
  have hh := same hu hv
  rw [weight,weight,he] at hh
  exact h (Prod.ext (point_inj hk (mem_product.mp (mem_filter.mp hu).1).1
    (mem_product.mp (mem_filter.mp hv).1).1 (Nat.add_right_cancel hh)) he)

end Erdos749.Split
