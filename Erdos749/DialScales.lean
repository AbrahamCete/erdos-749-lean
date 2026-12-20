import Erdos749.DialLetters

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Dial
open Trellis

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w M T R : ℕ}
variable {x y z : ZMod p}
variable [Fact p.Prime]

variable {a b c d ν δ : ZMod p}

def raw (M : ℕ) (ν : ZMod p) := (letters p M).image fun q => q.eval ν

def scales (M : ℕ) (ν : ZMod p) :=
  (raw M ν ×ˢ raw M ν).image fun k => k.1/(k.1+k.2)

lemma scales_size (M : ℕ) (ν : ZMod p) : (scales M ν).card ≤ 4*M^4 := by
  apply card_image_le.trans
  rw [card_product]
  have h : (raw M ν).card ≤ 2*M^2 := card_image_le.trans (letters_size p M)
  exact (Nat.mul_le_mul h h).trans (le_of_eq (by ring))

structure Certain (M : ℕ) (ν : ZMod p) : Prop where
  nonsquare : ¬IsSquare ν
  good : ∀ a ∈ raw M ν, ∀ b ∈ raw M ν, ∀ c ∈ raw M ν, ∀ d ∈ raw M ν,
    a*(c+d) + c*(a+b) ≠ 0

omit [Fact p.Prime] in
lemma Layout.prime_lt (h : Layout p M R T) : 7 < p :=
  lt_of_lt_of_le (by decide : 7 < 1024) (h.base.trans h.lt.le)

theorem Layout.pick (h : Layout p M R T) : ∃ ν : ZMod p, Certain M ν := by
  obtain ⟨ν,hν,hg⟩ := choose_clean h.prime_lt (stamps p M)
    (fun _ hq => clean h hq) (stamps_size h)
  refine ⟨ν,hν,?_⟩
  intro a ha b hb c hc d hd
  obtain ⟨a,ha',rfl⟩ := mem_image.mp ha
  obtain ⟨b,hb',rfl⟩ := mem_image.mp hb
  obtain ⟨c,hc',rfl⟩ := mem_image.mp hc
  obtain ⟨d,hd',rfl⟩ := mem_image.mp hd
  have hh := hg (stamp a b c d)
    (mem_image.mpr ⟨((a,b),(c,d)),mem_product.mpr ⟨mem_product.mpr ⟨ha',hb'⟩,
      mem_product.mpr ⟨hc',hd'⟩⟩,rfl⟩)
  simpa only [stamp,Polynomial.eval_add,Polynomial.eval_mul] using hh

lemma raw_square (hi : 0 < i) (hu : i ≤ M) (hd : δ ∈ ({1,ν} : Finset (ZMod p))) :
    δ*(i:ZMod p)^2 ∈ raw M ν := by
  have hh : i^2 ∈ unitBox (M^2) := mem_Icc.mpr
    ⟨by exact Nat.pow_pos hi,Nat.pow_le_pow_left hu _⟩
  rcases mem_insert.mp hd with rfl|he
  · exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨_,hh,mem_insert_self ..⟩,by simp⟩
  rw [mem_singleton.mp he]
  exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨_,hh,mem_insert_of_mem (mem_singleton_self _)⟩,
    by simp [mul_comm]⟩

lemma scale_mem (ha : a ∈ raw M ν) (hb : b ∈ raw M ν) :
    a/(a+b) ∈ scales M ν := mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩

namespace Certain
variable (h : Certain M ν)
include h

lemma add_raw (ha : a ∈ raw M ν) (hb : b ∈ raw M ν) : a+b ≠ 0 := by
  intro he
  exact h.good a ha b hb a ha b hb (by rw [he,mul_zero,add_zero])

lemma scale_pos (ha : a ∈ scales M ν) : a ≠ 0 := by
  obtain ⟨⟨a,b⟩,hg,rfl⟩ := mem_image.mp ha
  obtain ⟨ha,hb⟩ := mem_product.mp hg
  change a/(a+b) ≠ 0
  apply div_ne_zero _ (h.add_raw ha hb)
  intro he
  exact h.good a ha b hb a ha b hb (by rw [he,zero_mul,add_zero])

lemma sum_pos (ha : a ∈ scales M ν) (hb : b ∈ scales M ν) : a+b ≠ 0 := by
  obtain ⟨⟨a,b⟩,hg,rfl⟩ := mem_image.mp ha
  obtain ⟨⟨c,d⟩,hk,rfl⟩ := mem_image.mp hb
  obtain ⟨ha,hb⟩ := mem_product.mp hg
  obtain ⟨hc,hd⟩ := mem_product.mp hk
  change a/(a+b) + c/(c+d) ≠ 0
  rw [div_add_div _ _ (h.add_raw ha hb) (h.add_raw hc hd)]
  exact div_ne_zero (by simpa only [mul_comm (a+b) c] using h.good a ha b hb c hc d hd)
    (mul_ne_zero (h.add_raw ha hb) (h.add_raw hc hd))

end Certain

end Erdos749.Dial
