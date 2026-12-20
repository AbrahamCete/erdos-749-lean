import Erdos749.CascadeSignal

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

open Erdos749.Coupled.Plan (prune prune_spec)

structure Clock where
  h : ℕ
  e : ℕ
  room : 2*e < h
  many : 4 ≤ e

namespace Clock
variable (c : Clock)

def radix := 2^c.h

def s : Tagged.Scheme where
  h := c.h
  e := c.e
  t := 1
  g := c.e^2+8*c.h
  mult := by have := c.room; omega
  room := c.room
  rate_pos := c.many
  tag_pos := by decide
  moment := by
    have := Nat.mul_le_mul_right c.h c.room
    nlinarith [c.room]
  thin := by
    rw [mul_one]
    exact Nat.le_mul_of_pos_right _ (by have := c.room; omega)

def Active (k l : ℕ) := c.h*l ≤ 1+c.e*(k+l)
def start := c.s.start
def supply (k : ℕ) := 2^((c.e-2)*k)
def used : ℕ → Finset ℕ
  | 0 => ∅
  | j+1 => used j ∪ prune (c.s.shell j \ used j) (c.supply j)
def bins (k : ℕ) := prune (c.s.shell k \ c.used k) (c.supply k)

lemma bins_sub (k : ℕ) : c.bins k ⊆ c.s.shell k :=
  (prune_spec _ _).1.trans sdiff_subset

lemma used_succ (k : ℕ) : c.used (k+1) = c.used k ∪ c.bins k := by rw [used,bins]

lemma separate {k l a : ℕ} (h : l < k) (ha : a ∈ c.bins k) : a ∉ c.bins l := by
  intro hl
  have hm : Monotone c.used :=
    monotone_nat_of_le_succ (fun j => by rw [c.used_succ]; exact subset_union_left)
  have he : a ∈ c.used (l+1) := by rw [c.used_succ]; exact mem_union_right _ hl
  exact (mem_sdiff.mp ((prune_spec _ _).1 ha)).2 (hm h he)

lemma used_bound (k) : (c.used k).card ≤ c.supply k := by
  induction k with
  | zero => simp [used]
  | succ k ih =>
    rw [c.used_succ]
    apply (card_union_le _ _).trans
    rw [bins,(prune_spec _ _).2]
    apply le_trans (Nat.add_le_add ih (min_le_right _ _))
    rw [← mul_two,supply,supply,← pow_succ]
    apply Nat.pow_le_pow_right (by norm_num)
    rw [Nat.mul_succ]
    have := c.many
    omega

lemma bins_size {k : ℕ} (hk : c.start ≤ k) : (c.bins k).card = c.supply k := by
  have ht := c.many
  have hk' : 0 < k := by unfold start Tagged.Scheme.start at hk; omega
  have hh : c.supply k*2 ≤ (c.s.shell k).card := by
    refine le_trans ?_ ((c.s.selected k).many hk)
    rw [supply,← pow_succ]
    apply Nat.pow_le_pow_right (by norm_num)
    change (c.e-2)*k+1 ≤ (c.e-1)*k
    rw [Nat.sub_mul,Nat.sub_mul]
    have := Nat.mul_le_mul_right k ht
    omega
  rw [bins,(prune_spec _ _).2,min_eq_right]
  have := c.used_bound k
  have := card_le_card_sdiff_add_card (s := c.s.shell k) (t := c.used k)
  omega

def digit (k a : ℕ) : Word := fun i => if i < k then c.s.x i a else 0
def words (k) := (c.bins k).image (c.digit k)

lemma small (k) : Small k c.h (c.words k) := by
  intro v hv
  obtain ⟨a,_,rfl⟩ := mem_image.mp hv
  refine ⟨fun i hi => ?_,fun i hi => by simp [digit,not_lt.mpr hi]⟩
  simp only [digit,hi,↓reduceIte]
  exact c.s.x_lt _ _

lemma size {k : ℕ} (hk : c.start ≤ k) : (c.words k).card = c.supply k := by
  rw [words,card_image_of_injOn _, c.bins_size hk]
  intro a ha b hb he
  apply c.s.shell_inj (c.bins_sub _ ha) (c.bins_sub _ hb)
  intro i hi
  simpa [digit,hi] using congrFun he i

lemma upper (k) : (c.words k).card ≤ 2^(c.e*k) :=
  card_image_le.trans ((card_le_card (c.bins_sub _)).trans (c.s.shell_size _))

end Clock

end Erdos749.Cascade
