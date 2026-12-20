import Erdos749.PulseRows

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Pulse

/-! Give each full upper word an independent colour. Only roots
having a second representative require any attention. -/

namespace Plan
open Erdos749.Tagged.Scheme (flip_sum)
variable (a : Plan) {p k l : ℕ} {R : Row p} {x : Link}

def shades (k : ℕ) := range (2^(a.b*k))
abbrev Paint (k : ℕ) := ↥(a.full k) → ↥(a.shades k)
def colour (k : ℕ) (σ : a.Paint k) (w : Word) : ℕ :=
  if h : w ∈ a.full k then (σ ⟨w,h⟩).val else 0
def bin (k j : ℕ) (σ : a.Paint k) (y : Link) := a.colour k σ y.1 = j
def tally (R : Row p) (k l j : ℕ) (σ : a.Paint k) (x) :=
  (fibre R k l (a.kit.pool k l) x).filter (a.bin k j σ)
def riskAt (R : Row p) (k l : ℕ) (x) :=
  (a.shades k).biUnion fun j =>
    univ.filter (fun σ => a.g+1 ≤ (a.tally R k l j σ x).card)
def bad (R : Row p) (k l : ℕ) (σ : a.Paint k) :=
  (repeaters R k l (a.kit.pool k l)).filter fun x => σ ∈ a.riskAt R k l x

lemma in_shades (σ : a.Paint k) (w : Word) : a.colour k σ w ∈ a.shades k := by
  unfold colour
  split_ifs
  · exact (σ _).property
  · exact mem_range.mpr (by positivity)

lemma on_top (hy : x ∈ a.kit.pool k l) : x.1 ∈ a.full k := (mem_product.mp hy).1

lemma upper_inj (R : Row p) (x : Link) :
    Set.InjOn (Prod.fst : Link → Word) ↑(fibre R k l (a.kit.pool k l) x) := by
  intro y hy z hz he
  obtain ⟨hy,hy'⟩ := mem_filter.mp hy
  obtain ⟨hz,hz'⟩ := mem_filter.mp hz
  exact Prod.ext he (aligned_right
    (a.code.small univ l y.2 (mem_product.mp (a.kit.sub _ _ hy)).2)
    (a.code.small univ l z.2 (mem_product.mp (a.kit.sub _ _ hz)).2) (hy'.symm.trans hz').1
    (fun i _ => congrFun he i))

lemma one_colour (h : a.kit.Thin R k l) (hx : x ∈ a.kit.pool k l) (j : ℕ) :
    (univ.filter (fun σ => a.g+1 ≤ (a.tally R k l j σ x).card)).card *
        (2^(a.b*k))^(a.g+1) ≤ (2^(3*k))^(a.g+1) * Fintype.card (a.Paint k) := by
  have he := Relay.subset_rate (a.full k) (a.shades k)
    (fibre R k l (a.kit.pool k l) x) Prod.fst (a.bin k j)
    (fun _ hy => a.on_top (mem_filter.mp hy).1)
    (by
      intro y _ h' σ τ hs ht
      apply Subtype.ext
      simpa only [bin,colour,dite_eq_left h'] using Eq.trans hs ht.symm)
    (fun _ _ hv _ hw hh => a.upper_inj R x (mem_filter.mp hv).1 (mem_filter.mp hw).1 hh) (a.g+1)
  rw [show (a.shades k).card = 2^(a.b*k) by rw [shades,card_range]] at he
  exact he.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (h _ hx) _))

lemma all_colours (h : a.kit.Thin R k l) (hx : x ∈ a.kit.pool k l) :
    (a.riskAt R k l x).card * 2^(a.b*k*a.g) ≤
      2^((3*k)*(a.g+1)) * Fintype.card (a.Paint k) := by
  have hh := sum_le_sum (s := a.shades k) fun j _ => a.one_colour h hx j
  rw [← Finset.sum_mul,sum_const,smul_eq_mul,show (a.shades k).card = 2^(a.b*k) by
    rw [shades,card_range],pow_succ,mul_comm (2^(a.b*k)),← mul_assoc] at hh
  rw [pow_mul _ (a.b*k),pow_mul _ (3*k)]
  unfold riskAt
  apply (Nat.mul_le_mul_right _ card_biUnion_le).trans
  exact le_of_mul_le_mul_right hh (show 0 < 2^(a.b*k) by positivity)

lemma expected (h : a.kit.Thin R k l) :
    (∑ σ, (a.bad R k l σ).card) * 2^(a.b*k*a.g) ≤
      (repeaters R k l (a.kit.pool k l)).card *
        (2^((3*k)*(a.g+1)) * Fintype.card (a.Paint k)) := by
  let T := repeaters R k l (a.kit.pool k l)
  have he := flip_sum univ T (a.bad R k l) (a.riskAt R k l)
    (fun _ _ => filter_subset _ _) (fun _ _ => subset_univ _)
    (fun _ _ x hx => by simp [bad,show x ∈ repeaters R k l (a.kit.pool k l) from hx]) (fun _ => 1)
  simp only [mul_one,sum_const,smul_eq_mul] at he
  rw [he,Finset.sum_mul]
  apply le_trans (sum_le_sum (s := T) (fun _ hx => a.all_colours h (mem_filter.mp hx).1))
  rw [sum_const,smul_eq_mul]

def Pass (R : Row p) (k l : ℕ) (σ : a.Paint k) :=
  (a.bad R k l σ).card * 2^(3*k) ≤ 2^(a.rate*k)

lemma pass_risk (h : a.kit.Ready R k l) : Risk univ (2^(2*k)) (a.Pass R k l) := by
  apply Risk.markov (T := 2^(a.rate*k)) (f := fun σ => (a.bad R k l σ).card * 2^(3*k))
    (by positivity) _ (fun _ _ hh => hh)
  rw [← Finset.sum_mul,card_univ]
  apply le_of_mul_le_mul_right _ (show 0 < 2^(a.b*k*a.g) by positivity)
  have hh := Nat.mul_le_mul_right (2^(5*k)) (a.expected h.1)
  have hm := Nat.mul_le_mul_right (Fintype.card (a.Paint k)) h.2
  rw [show 5*k = 3*k+2*k by omega,pow_add _ (3*k)] at hh
  change (repeaters R k l (a.kit.pool k l)).card * 2^(5*k+(3*k)*(a.g+1)) *
      Fintype.card (a.Paint k) ≤ 2^(a.rate*k+a.b*k*a.g) * Fintype.card (a.Paint k) at hm
  rw [pow_add _ (5*k),pow_add _ (a.rate*k)] at hm
  rw [show 5*k = 3*k+2*k by omega,pow_add _ (3*k)] at hm
  exact (le_trans (le_of_eq (by ring)) hh).trans (le_trans (le_of_eq (by ring))
    (hm.trans (le_of_eq (by ring))))

end Plan

end Erdos749.Pulse
