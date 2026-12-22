import Erdos749.ReedGarden

/-! A product cannot change hands by exchanging a nonempty collection of
short primes. The only possible ambiguity is exchanging the two sides. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {s t a b B : Bed} {p q p' q' : Word} {d j : ℕ}

lemma primes.mem (hs : primes s) (hp : Irreducible p) (h : p ∣ factors s) : p ∈ s := by
  obtain ⟨q,hq,he⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
  exact assoc_word (hp.associated_of_dvd (hs _ hq) he) ▸ hq

lemma primes.identify (hs : primes s) (ht : primes t) (h : factors s = factors t) : s = t := by
  ext p
  constructor
  · intro hp
    exact ht.mem (hs _ hp) (h ▸ (show p ∣ factors s from dvd_prod_of_mem id hp))
  · intro hp
    exact hs.mem (ht _ hp) (h.symm ▸ (show p ∣ factors t from dvd_prod_of_mem id hp))

lemma balance (s a : Bed) : weight (s \ a) + weight (s ∩ a) = weight s := by
  have hh := sum_sdiff (f:=natDegree) (inter_subset_left (s₁:=s) (s₂:=a))
  rwa [show s \ (s ∩ a) = s \ a by ext; simp] at hh

theorem Opposite.unique (h : Opposite s t) (hs : primes s) (ht : primes t)
    (ha : primes a) (hb : primes b) (he : factors s * factors t = factors a * factors b)
    (hw : weight s = weight a) : s = a ∧ t = b := by
  have hd : a \ s ⊆ t := by
    intro x hx
    obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
    have hu := ha _ hx
    have hv : x ∣ factors s * factors t := by
      rw [he]
      exact dvd_mul_of_dvd_left (dvd_prod_of_mem id hx) _
    exact ht.mem hu ((hu.prime.dvd_or_dvd hv).resolve_left (fun h => hx' (hs.mem hu h)))
  have hh : weight (s \ a) = weight (a \ s) := by
    have h₁ := balance s a
    have h₂ := balance a s
    rw [inter_comm a s] at h₂
    omega
  obtain ⟨h₁,h₂⟩ := h _ sdiff_subset _ hd hh
  have heq := Subset.antisymm (sdiff_eq_empty_iff_subset.mp h₁) (sdiff_eq_empty_iff_subset.mp h₂)
  subst a
  exact ⟨rfl,ht.identify hb (mul_left_cancel₀ hs.ne he)⟩

def ripeAt (j d : ℕ) := 2*(488*j*cutoff j)+64 ≤ d

def crop (s : Bed) (p : Word) := p * factors s

structure Ripe (B : Bed) (j d : ℕ) (s : Bed) (p : Word) : Prop where
  row : Row B j 0 s
  tall : ripeAt j d
  head : p ∈ ore B (d - weight s)

namespace Ripe
variable (h : Ripe B j d s p)
include h

theorem large : 2*weight s+64 ≤ d := by
  have hu := h.row.total
  have hv := h.tall
  unfold ripeAt at hv
  omega

theorem prime : Irreducible p := (mem_ore.mp h.head).1

theorem height : p.natDegree + weight s = d := by
  rw [(mem_ore.mp h.head).2.1]
  exact Nat.sub_add_cancel (by have := h.large; omega)

theorem shape : (crop s p).IsMonicOfDegree d := by
  have hn := mul_ne_zero h.prime.ne_zero h.row.good.ne
  exact ⟨by rw [crop,natDegree_mul h.prime.ne_zero h.row.good.ne,h.row.good.degree,h.height],
    bit_unit (leadingCoeff_ne_zero.mpr hn)⟩

theorem support : ∃ u : Bed, primes u ∧ distinct u ∧ #u ≤ 488*j+1 ∧ crop s p = factors u := by
  have hh : p.natDegree ∉ gaps s s := beyond (by have := h.height; have := h.large; omega)
  refine ⟨insert p s,?_,h.row.apart.expand hh,?_,(prod_insert (fresh hh)).symm⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact h.prime
    · exact h.row.good _ hq
  · rw [card_insert_of_notMem (fresh hh)]
    exact Nat.add_le_add_right h.row.count _

theorem matched (h' : Ripe B j d a p') (hd : p ∣ crop a p') : p = p' := by
  rcases h.prime.prime.dvd_or_dvd hd with he|he
  · exact assoc_word (h.prime.associated_of_dvd h'.prime he)
  · have hh := natDegree_le_of_dvd he h'.row.good.ne
    rw [h'.row.good.degree] at hh
    have := h.large
    have := h'.large
    have := h.height
    omega

end Ripe

theorem positions (h : Opposite s t) (hs : Ripe B j d s p) (ht : Ripe B j d t q)
    (ha : Ripe B j d a p) (hb : Ripe B j d b q')
    (he : crop s p * crop t q = crop a p * crop b q') :
    s = a ∧ t = b ∧ q = q' := by
  have hw : weight s = weight a := Nat.add_left_cancel (hs.height.trans ha.height.symm)
  have he' : crop t q * factors s = crop b q' * factors a := by
    apply mul_right_cancel₀ hs.prime.ne_zero
    unfold crop at *
    linear_combination he
  have hd : q ∣ crop b q' * factors a := he' ▸
    (show q ∣ crop t q * factors s from dvd_mul_of_dvd_left (dvd_mul_right q _) _)
  have hq : q = q' := by
    rcases ht.prime.prime.dvd_or_dvd hd with hh|hh
    · exact ht.matched hb hh
    have hh' := natDegree_le_of_dvd hh ha.row.good.ne
    rw [ha.row.good.degree] at hh'
    have := ha.large
    have := ht.large
    have := ht.height
    omega
  subst q'
  have hu : factors s * factors t = factors a * factors b := by
    apply mul_left_cancel₀ (mul_ne_zero hs.prime.ne_zero ht.prime.ne_zero)
    unfold crop at he
    linear_combination he
  obtain ⟨rfl,rfl⟩ := h.unique hs.row.good ht.row.good ha.row.good hb.row.good hu hw
  exact ⟨rfl,rfl,rfl⟩

end Erdos749.Reed
