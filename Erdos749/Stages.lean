import Erdos749.PrimeStep

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Packets

/-!
Build a nested sequence of finite witnesses. New generators start
beyond all old sums; the old/new convolution, not just individual
block sparsity, is bounded during the extension.
-/

structure Stage (h K : ℕ) where
  p : ℕ
  D : Finset ℕ
  big : (base h K)^h < p
  span : D ⊆ range ((K+6)*p^2)
  size : D.card ≤ 4*K*p
  bound : ∀ n, ways D D n ≤ cap (degree h) K

variable {h K : ℕ}

def Stage.endpoint (X : Stage h K) := (K+6)*X.p^2

lemma Stage.positive (X : Stage h K) : 0 < X.p :=
  lt_of_le_of_lt (Nat.zero_le _) X.big

def Extends (X Y : Stage h K) :=
  X.D ⊆ Y.D ∧ (∀ a ∈ Y.D, a < 2*Y.p^2 → a ∈ X.D) ∧
  X.p^(h+1) < Y.p^h ∧ (holes Y.D Y.endpoint).card ≤ 23*Y.p^2

theorem extend_prime (X : Stage h K) {q : ℕ} (hq : q.Prime)
    (hpq : X.p^(h+1) < q^h) :
    ∃ Y : Stage h K, Extends X Y ∧ Y.p = q := by
  let _ : Fact q.Prime := ⟨hq⟩
  obtain ⟨hq',hd,ht⟩ := prime_bounds X.big hpq
  have hb : (base h K)^h < q := X.big.trans (by omega)
  have hs : X.D ⊆ range (q^2) := Subset.trans X.span (range_mono ht.le)
  obtain ⟨P,hP,hc,hh,hr,hm⟩ := extend_packet hs hq' (degree_gt h) (degree_even h)
    (enough_polys X.big hpq X.size) K
  have hu : X.D ∪ P ⊆ range ((K+6)*q^2) := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    · have h := mem_range.mp (hs hx)
      exact mem_range.mpr (by nlinarith)
    · exact mem_range.mpr (hP x hx).2
  have hw : (X.D ∪ P).card ≤ 4*K*q := by
    apply (card_union_le _ _).trans
    linarith only [X.size,hc,Nat.mul_le_mul_left (2*K) hd.le]
  let Y : Stage h K := ⟨q,X.D ∪ P,hb,hu,hw,
    ways_disjoint_stage hs (fun a ha => (hP a ha).1) X.bound hr hm⟩
  refine ⟨Y,⟨subset_union_left,?_,hpq,(holes_mono subset_union_right _).trans hh⟩,rfl⟩
  intro a ha h
  rcases mem_union.mp ha with ha | ha
  · exact ha
  · exact ((hP a ha).1.not_gt h).elim

lemma extend_exists (hh : 0 < h) (X : Stage h K) :
    ∃ Y : Stage h K, Extends X Y ∧ Y.p^h ≤ 4^h*X.p^(h+1) := by
  obtain ⟨q,hq,h₁,h₂⟩ := prime_between_powers X.positive hh
  obtain ⟨Y,he,he'⟩ := extend_prime X hq h₁
  exact ⟨Y,he,by rw [he']; exact h₂⟩

def emptyStage (h K : ℕ) : Stage h K :=
  ⟨(base h K)^h+1, ∅, Nat.lt_succ_self _, empty_subset _, by simp, by simp [ways, solutions]⟩

def stage (hh : 0 < h) (K : ℕ) : ℕ → Stage h K
  | 0 => emptyStage h K
  | n+1 => (extend_exists hh (stage hh K n)).choose

theorem step (hh : 0 < h) (K n : ℕ) :
    Extends (stage hh K n) (stage hh K (n+1)) ∧
    (stage hh K (n+1)).p^h ≤ 4^h*(stage hh K n).p^(h+1) :=
  (extend_exists hh (stage hh K n)).choose_spec

lemma prime_mono (hh : 0 < h) (K : ℕ) : StrictMono (fun j => (stage hh K j).p) := by
  apply strictMono_nat_of_lt_succ
  intro j
  have hh' := (prime_bounds (stage hh K j).big (step hh K j).1.2.2.1).2.1
  omega

lemma set_mono (hh : 0 < h) (K : ℕ) : Monotone (fun j => (stage hh K j).D) :=
  monotone_nat_of_le_succ (fun j => (step hh K j).1.1)

def assembly (hh : 0 < h) (K : ℕ) := {a | ∃ j, a ∈ (stage hh K j).D}

lemma stabilize (hh : 0 < h) (K j : ℕ) {a : ℕ}
    (ha : a ∈ assembly hh K) (h : a < 2*(stage hh K (j+1)).p^2) :
    a ∈ (stage hh K j).D := by
  obtain ⟨i,hi⟩ := ha
  induction i with
  | zero => exact set_mono hh K (Nat.zero_le j) hi
  | succ i ih =>
    by_cases h' : i < j
    · exact set_mono hh K h' hi
    have hu := (prime_mono hh K).monotone (Nat.succ_le_succ (not_lt.mp h'))
    have hl := h.trans_le (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hu 2))
    exact ih ((step hh K i).1.2.1 a hi hl)

end Erdos749.Packets
