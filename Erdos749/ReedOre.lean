import Erdos749.ReedSplit
import Mathlib.FieldTheory.Finite.Extension

/-! A supply of distinct prime polynomials in each degree, after a
forbidden list of at most one place per degree. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {B : Finset Word} {d : ℕ}

def Clean (B : Finset Word) := Set.InjOn natDegree (↑B : Set Word)

def ore (B : Finset Word) (d : ℕ) :=
  (box (d+1)).filter fun p => Irreducible p ∧ p.natDegree = d ∧ p ∉ B

@[simp] theorem mem_ore {p : Word} : p ∈ ore B d ↔
    Irreducible p ∧ p.natDegree = d ∧ p ∉ B := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  rw [mem_box,degree_eq_natDegree h.1.ne_zero,h.2.1]
  exact_mod_cast Nat.lt_succ_self _

lemma fibre_limit (B : Finset Word) (hc : Clean B) (d : ℕ) :
    #(B.filter fun p => p.natDegree = d) ≤ 1 := by
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨hx,h₁⟩ := mem_filter.mp hx
  obtain ⟨hy,h₂⟩ := mem_filter.mp hy
  exact hc hx hy (h₁.trans h₂.symm)

lemma minpoly_count {L : Type*} [Field L] [Fintype L] [Algebra Bit L]
    (hd : Module.finrank Bit L = d) (p : Word) :
    #(univ.filter fun x : L => minpoly Bit x = p) ≤ d := by
  let T := univ.filter fun x : L => minpoly Bit x = p
  change #T ≤ _
  by_cases hn : T.Nonempty
  · obtain ⟨x,hx⟩ := hn
    have hx' := (mem_filter.mp hx).2
    have hu : T ⊆ (p.aroots L).toFinset := by
      intro y hy
      have hh := (mem_filter.mp hy).2
      rw [Multiset.mem_toFinset,mem_aroots,← hh]
      exact ⟨minpoly.ne_zero (IsIntegral.of_finite _ _),minpoly.aeval _ _⟩
    refine (card_le_card hu).trans ((Multiset.toFinset_card_le _).trans
      ((card_roots' _).trans (natDegree_map_le.trans ?_)))
    rw [← hx',← hd]
    exact minpoly.natDegree_le _
  · simp [not_nonempty_iff_eq_empty.mp hn]

lemma tiny_divisor {r : ℕ} (h : r ∣ d) (hd : d ≠ 0) (hn : r ≠ d) : r ≤ d/2 := by
  obtain ⟨m,he⟩ := h
  have hm : 2 ≤ m := by
    by_contra! h
    interval_cases m <;> simp_all
  have hh := Nat.mul_le_mul_left r hm
  omega

lemma supply (B : Finset Word) (hc : Clean B) (hd : d ≠ 0) :
    2^d ≤ d * (#(ore B d) + 1 + 2^(d/2+1)) := by
  let L := GaloisField 2 d
  let _ : Fintype L := Fintype.ofFinite _
  let T := B.filter fun p => p.natDegree = d
  let U := ore B d ∪ T ∪ box (d/2+1)
  have he : Module.finrank Bit L = d := GaloisField.finrank 2 hd
  have hq : Fintype.card L = 2^d := Fintype.card_eq_nat_card.trans (GaloisField.card 2 d hd)
  have hm (x : L) (hx : x ∈ univ) : minpoly Bit x ∈ U := by
    have h₁ := IsIntegral.of_finite Bit x
    have h₂ := minpoly.irreducible h₁
    by_cases h : (minpoly Bit x).natDegree = d
    · by_cases hb : minpoly Bit x ∈ B
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hb,h⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_ore.mpr ⟨h₂,h,hb⟩))
    have ht : (minpoly Bit x).natDegree ∣ d := by
      exact (h₂.natDegree_dvd_finrank (Normal.splits (inferInstance : Normal Bit L) x)).trans
        (dvd_of_eq he)
    refine mem_union_right _ (mem_box.mpr ?_)
    rw [degree_eq_natDegree h₂.ne_zero]
    exact_mod_cast Nat.lt_succ_of_le (tiny_divisor ht hd h)
  rw [← hq,← card_univ]
  refine (card_le_mul_card_image_of_maps_to (f:=minpoly Bit) hm d
    (fun p _ => minpoly_count he p)).trans (Nat.mul_le_mul_left _ ?_)
  rw [← card_box]
  exact (card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
    (Nat.add_le_add_left (fibre_limit B hc d) _)) _)

end Erdos749.Reed
