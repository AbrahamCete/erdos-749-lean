import Erdos749.ReedOpposite

/-! Allowed changes of a pair of beds in a single logarithmic band. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

variable {B s t : Bed} {p : Word} {x : Twin} {j k c : ℕ}

def cutoff (j : ℕ) := 2^(1000*(j+1))

lemma cutoff_step (j : ℕ) : cutoff (j+1) = cutoff j * 2^1000 := by
  unfold cutoff
  rw [Nat.mul_add _ (j+1) 1,mul_one,pow_add]

lemma cutoff_large (j : ℕ) : 64 ≤ cutoff j :=
  show 2^6 ≤ 2^(1000*(j+1)) from Nat.pow_le_pow_right (by decide) (by omega)

lemma cutoff_grow (j : ℕ) : cutoff j ≤ cutoff (j+1) :=
  Nat.pow_le_pow_right (by decide) (by omega)

def localPart (j : ℕ) (s : Bed) := s.filter fun p => cutoff j ≤ p.natDegree

structure Row (B : Bed) (j k : ℕ) (s : Bed) : Prop where
  good : primes s
  apart : distinct s
  safe : ∀ p ∈ s, p ∉ B
  count : #s ≤ 488*j+k
  below : ∀ p ∈ s, p.natDegree < cutoff (j+1)
  active : #(localPart j s) = k

structure Layer (B : Bed) (j k c : ℕ) (x : Twin) : Prop where
  left : Row B j k x.1
  right : Row B j c x.2
  noTrade : Opposite x.1 x.2

theorem Row.start (hs : primes s) (ha : distinct s) (hb : ∀ p ∈ s, p ∉ B)
    (hc : #s ≤ 488*j) (hd : ∀ p ∈ s, p.natDegree < cutoff j) : Row B j 0 s :=
  ⟨hs,ha,hb,hc,fun p hp => (hd p hp).trans_le (cutoff_grow j),
    card_eq_zero.mpr (filter_eq_empty_iff.mpr fun p hp => (hd p hp).not_ge)⟩

theorem Row.zero (B : Bed) : Row B 0 0 ∅ := by
  refine Row.start ?_ ?_ ?_ ?_ ?_
  · simp [primes]
  · simp [distinct]
  · simp
  · simp
  · simp

theorem Row.advance (h : Row B j 488 s) : Row B (j+1) 0 s :=
  Row.start h.good h.apart h.safe (by simpa [Nat.mul_add] using h.count) h.below

theorem Row.expand (h : Row B j k s) (hg : p.natDegree ∉ gaps s s)
    (hb : p.natDegree ∈ band (cutoff j)) (hp : Irreducible p) (hn : p ∉ B) :
    Row B j (k+1) (insert p s) := by
  have hh := fresh hg
  obtain ⟨he,hf⟩ := mem_Ico.mp hb
  refine ⟨?_,h.apart.expand hg,?_,?_,?_,?_⟩
  · intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact hp
    · exact h.good _ hq
  · intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · exact hn
    · exact h.safe _ hq
  · rw [card_insert_of_notMem hh,← Nat.add_assoc]
    exact Nat.add_le_add_right h.count _
  · intro q hq
    rcases mem_insert.mp hq with rfl|hq
    · rwa [cutoff_step]
    · exact h.below _ hq
  · unfold localPart
    rw [filter_insert,ite_eq_left he,card_insert_of_notMem (fun hu => hh (mem_filter.mp hu).1)]
    exact congrArg Nat.succ h.active

theorem Layer.swap (h : Layer B j k c x) : Layer B j c k x.swap :=
  ⟨h.right,h.left,h.noTrade.symm⟩

theorem Layer.advance (h : Layer B j 488 488 x) : Layer B (j+1) 0 0 x :=
  ⟨h.left.advance,h.right.advance,h.noTrade⟩

theorem Layer.few (h : Layer B j k c x) (hk : k ≤ 488) (hc : c ≤ 488) :
    #(forbidden x) ≤ cutoff j := by
  have hs : #x.1 ≤ 488*(j+1) := h.left.count.trans (by omega)
  have ht : #x.2 ≤ 488*(j+1) := h.right.count.trans (by omega)
  exact (forbidden_card hs ht).trans (Nat.pow_le_pow_right (by decide) (by omega))

def offers (B : Bed) (j : ℕ) (x : Twin) := vein B (cutoff j) (forbidden x)

def sow (x : Twin) (p : Word) : Twin := (insert p x.1, x.2)

lemma open_offer (hh : p ∈ offers B j x) :
    p ∉ x.1 ∧ cutoff j ≤ p.natDegree := by
  obtain ⟨hb,hf,_⟩ := mem_vein.mp hh
  exact ⟨fresh (fun hd => hf (mem_union_left _ hd)),(mem_Ico.mp hb).1⟩

theorem Layer.expand (h : Layer B j k c x) (hh : p ∈ offers B j x) :
    Layer B j (k+1) c (sow x p) := by
  obtain ⟨hb,hf,hp,hn⟩ := mem_vein.mp hh
  exact ⟨h.left.expand (fun hd => hf (mem_union_left _ hd)) hb hp hn, h.right,
    h.noTrade.expand (fun hd => hf (mem_union_right _ hd))⟩

end Erdos749.Reed
