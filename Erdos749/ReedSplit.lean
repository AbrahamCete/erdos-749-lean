import Erdos749.ReedWindow

/-! Degree subset sums count factorizations, not ordered lists of roots. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {s t : Finset Word} {p q z : Word} {d e k l : ℕ}

theorem bit_unit {x : Bit} (h : x ≠ 0) : x = 1 := by
  revert x
  decide

theorem unit_word (h : IsUnit p) : p = 1 := by
  obtain ⟨x, hx, rfl⟩ := Polynomial.isUnit_iff.mp h
  rw [bit_unit hx.ne_zero, map_one]

theorem assoc_word (h : Associated p q) : p = q := by
  obtain ⟨u, rfl⟩ := h
  rw [unit_word u.isUnit, mul_one]

def factors (s : Finset Word) : Word := ∏ x ∈ s, x

def primes (s : Finset Word) : Prop := ∀ p ∈ s, Irreducible p

def weight (s : Finset Word) : ℕ := ∑ x ∈ s, x.natDegree

/-- Injectivity is only required inside one support. -/
def distinct (s : Finset Word) : Prop := Set.InjOn weight ↑s.powerset

lemma primes.mono (hs : primes s) (h : t ⊆ s) : primes t := fun _ hx => hs _ (h hx)

lemma primes.degree (hs : primes s) : (factors s).natDegree = weight s :=
  natDegree_prod s id fun _ hi => (hs _ hi).ne_zero

lemma primes.ne (hs : primes s) : factors s ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ h => (hs _ h).ne_zero

lemma primes.split (hs : primes s) (hd : p ∣ factors s) :
    ∃ t ⊆ s, p = factors t := by
  induction s using Finset.induction_on generalizing p with
  | empty =>
    refine ⟨∅, Subset.rfl, ?_⟩
    simp [factors] at hd ⊢
    exact unit_word (isUnit_of_dvd_one hd)
  | @insert a s ha ih =>
    have hprod : factors (insert a s) = a * factors s := prod_insert ha
    rw [hprod] at hd
    obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul.mp hd
    obtain ⟨t, ht, rfl⟩ := ih (hs.mono (subset_insert ..)) hv
    rcases (hs a (mem_insert_self ..)).dvd_iff.mp hu with hu|hu
    · exact ⟨t, ht.trans (subset_insert ..), by rw [unit_word hu, one_mul]⟩
    · exact ⟨insert a t, insert_subset_insert _ ht, by
        rw [← assoc_word hu]
        exact (prod_insert (show a ∉ t from fun h => ha (ht h))).symm⟩

/-- One candidate support on the left determines at most one support on the right. -/
def assignments (s t : Finset Word) (d : ℕ) :=
  (s.powerset ×ˢ t.powerset).filter fun pair => weight pair.1 + weight pair.2 = d

theorem distinct.assignments (ht : distinct t) (s : Finset Word) (d : ℕ) :
    #(Reed.assignments s t d) ≤ 2 ^ #s := by
  rw [← card_powerset]
  refine card_le_card_of_injOn Prod.fst (fun x hx =>
    (mem_product.mp (mem_filter.mp hx).1).1) ?_
  rintro ⟨a,b⟩ hx ⟨c,f⟩ hy (hac : a = c)
  subst c
  obtain ⟨hx, h₁⟩ := mem_filter.mp hx
  obtain ⟨hy, h₂⟩ := mem_filter.mp hy
  exact Prod.ext rfl (ht (mem_product.mp hx).2 (mem_product.mp hy).2
    (Nat.add_left_cancel (h₁.trans h₂.symm)))

def cuts (p : Word) (d : ℕ) (s : Finset Word) :=
  s.filter fun q => q.natDegree = d ∧ q ∣ p

theorem splits (hs : primes s) (ht : primes t) (hu : distinct t)
    (d : ℕ) (u : Finset Word) : #(cuts (factors s * factors t) d u) ≤ 2 ^ #s := by
  refine le_trans (card_le_card_of_surjOn
    (fun x : Finset Word × Finset Word => factors x.1 * factors x.2) ?_)
    (hu.assignments s d)
  intro x hx
  obtain ⟨_, hx, hd⟩ := mem_filter.mp hx
  obtain ⟨a, b, ha, hb, rfl⟩ := dvd_mul.mp hd
  obtain ⟨i, hi, rfl⟩ := hs.split ha
  obtain ⟨j, hj, rfl⟩ := ht.split hb
  rw [natDegree_mul (hs.mono hi).ne (ht.mono hj).ne, (hs.mono hi).degree,
    (ht.mono hj).degree] at hx
  exact ⟨(i,j),mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr hi,
    mem_powerset.mpr hj⟩, hx⟩,rfl⟩

/-- A packet of polynomials of one degree, with a bound on the number of factors. -/
structure Packet (s : Finset Word) (d k : ℕ) : Prop where
  shape : ∀ p ∈ s, p.IsMonicOfDegree d
  support : ∀ p ∈ s, ∃ u : Finset Word, primes u ∧ distinct u ∧ #u ≤ k ∧ p = factors u

def pairs (s t : Finset Word) (z : Word) := (s ×ˢ t).filter fun x => x.1 * x.2 = z

theorem Packet.pairs (hs : Packet s d k) (ht : Packet t e l) (z : Word) :
    #(Reed.pairs s t z) ≤ 2 ^ k := by
  by_cases h : (Reed.pairs s t z).Nonempty
  · obtain ⟨⟨p,q⟩, hpq⟩ := h
    obtain ⟨hh, he⟩ := mem_filter.mp hpq
    subst z
    obtain ⟨hp,hq⟩ := mem_product.mp hh
    obtain ⟨a,ha,_,hk,rfl⟩ := hs.support p hp
    obtain ⟨b,hb,hb',_,rfl⟩ := ht.support q hq
    refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_)
      ((splits ha hb hb' d s).trans (Nat.pow_le_pow_right (by decide) hk))
    · intro x hx
      obtain ⟨hm, he⟩ := mem_filter.mp hx
      have hh := (mem_product.mp hm).1
      exact mem_filter.mpr ⟨hh, (hs.shape _ hh).natDegree_eq, x.2, he.symm⟩
    · rintro ⟨x,y⟩ hx ⟨z,w⟩ hz (he : x = z)
      subst z
      obtain ⟨hm, h₁⟩ := mem_filter.mp hx
      exact Prod.ext rfl (mul_left_cancel₀ (hs.shape x (mem_product.mp hm).1).monic.ne_zero
        (h₁.trans (mem_filter.mp hz).2.symm))
  · simp [not_nonempty_iff_eq_empty.mp h]

end Erdos749.Reed
