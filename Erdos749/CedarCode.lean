import Erdos749.CedarRod

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {a b c d e f g h i j k l m n q r s t u v w x y z R H L N M : ℕ}

/-! Additive coding by products of small arities. -/

variable {U : Bars}

structure Spells (L b n : ℕ) (U : Bars) : Prop where
  size : width U = n
  many : U.length ≤ b
  good : ∀ p ∈ U, p.bounded L

lemma Spells.pad (h : Spells L b n U) (hw : b ≤ c) : Spells L c n U :=
  ⟨h.size,h.many.trans hw,h.good⟩

lemma Spells.depth (h : Spells L b n U) (hn : n ≤ 2^u) :
    ∀ p ∈ U, p.depth ≤ u := by
  intro p hp
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact p.lower.trans ((size_le_width hp).trans (h.size.le.trans hn))

lemma Spells.add (h : Spells L b n U) {p : Rod} (hp : p.bounded L) :
    Spells L (b+1) (p.size+n) (p::U) := by
  refine ⟨by simp [h.size], by simpa using Nat.succ_le_succ h.many,?_⟩
  intro q hq
  rcases List.mem_cons.mp hq with rfl|h'
  · exact hp
  · exact h.good _ h'

lemma bits (hL : 2 ≤ L) (hn : n < 2^h) : ∃ U, Spells L h n U := by
  induction h generalizing n with
  | zero =>
    rw [pow_zero] at hn
    exact ⟨[],by constructor <;> simp [show n = 0 by omega]⟩
  | succ h ih =>
    rw [pow_succ] at hn
    by_cases hw : n < 2^h
    · obtain ⟨U,hu⟩ := ih hw
      exact ⟨_,hu.pad (Nat.le_succ _)⟩
    obtain ⟨U,hu⟩ := ih (n := n-2^h) (by omega)
    have hh := hu.add (Rod.binary_bound hL h)
    rw [Rod.binary_size,Nat.add_sub_of_le (by omega)] at hh
    exact ⟨_,hh⟩

lemma arities (hR : 32 ≤ R) : 2 ≤ (R^4)^18 :=
  (show 2 ≤ R by omega).trans ((Nat.le_self_pow (by decide) _).trans (Nat.le_self_pow (by decide) _))

theorem compress (hR : 32 ≤ R) (hn : n ≤ 2^(R*m)) :
    ∃ U, Spells ((R^4)^18) (R^16+m) n U := by
  induction m generalizing n with
  | zero =>
    simp at hn
    have hh : 1 < 2^(R^16) := one_lt_pow₀ (by decide) (by positivity)
    exact bits (arities hR) (hn.trans_lt hh)
  | succ m ih =>
    by_cases hw : n < 2^(R^16)
    · obtain ⟨U,hu⟩ := bits (arities hR) hw
      exact ⟨_,hu.pad (by omega)⟩
    obtain ⟨k,hk,hkn,he⟩ := approximate hR (not_lt.mp hw)
    obtain ⟨p,hp,hp'⟩ := Rod.of_smooth hk
    have hh : n-k ≤ 2^(R*m) := by
      rw [mul_add,mul_one,add_comm,pow_add] at hn
      exact Nat.le_of_mul_le_mul_left (he.trans hn) (by positivity)
    obtain ⟨U,hu⟩ := ih hh
    have ha := hu.add hp'
    rw [hp,Nat.add_sub_of_le hkn] at ha
    exact ⟨_,ha⟩

structure Code (L h B : ℕ) where
  pay : ℕ → Bars
  spell : ∀ k, k ≤ 2^h → Spells L B k (pay k)
  full : pay (2^h) = [Rod.binary h]

namespace Code

variable {B : ℕ}

lemma empty (C : Code L h B) : C.pay 0 = [] := by
  have he := (C.spell 0 (Nat.zero_le _)).size
  cases hw : C.pay 0 with
  | nil => rfl
  | cons p U => rw [hw,width_cons] at he; have := p.pos; omega

lemma one (C : Code L h B) : 1 ≤ B := by
  have hh := (C.spell _ le_rfl).many
  rwa [C.full,List.length_singleton] at hh

theorem exists_code (hR : 32 ≤ R) (m : ℕ) :
    Nonempty (Code ((R^4)^18) (R*m) (R^16+m)) := by
  choose! f hf using fun k hk => compress (n:=k) (m:=m) hR hk
  let H := 2^(R*m)
  let g k := if k = H then [Rod.binary (R*m)] else f k
  refine ⟨g,fun k hk => ?_,ite_eq_left rfl⟩
  unfold g
  split
  next h =>
    subst k
    refine ⟨by simp [H],?_,?_⟩
    · simpa using (Nat.le_add_right (R^16) m |>.trans' (one_le_pow₀ (by omega : 1 ≤ R)))
    · simpa using Rod.binary_bound (arities hR) (R*m)
  next => exact hf _ hk

end Code

end Erdos749.Cedar
