import Erdos749.InflateMixed

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Packets.Clusters

variable {h K : ℕ}

/-!
A quantitative multi-scale extension of the two-scale toy problem.
The high digits are selected at a prescribed series of scales; all
these scales will share a single prime in the low digit.
-/

theorem prime_fit {u X R : ℕ} (hu : 0 < u) (hr : 0 < R) (hx : u*R^2 < X) :
    ∃ p : ℕ, p.Prime ∧ R < p ∧ X ≤ u*p^2 ∧ u*p^2 ≤ 4*X := by
  have he : ∃ n : ℕ, X ≤ u*n^2 := by
    refine ⟨X,le_trans (Nat.le_self_pow (by decide : 2 ≠ 0) _) ?_⟩
    exact Nat.le_mul_of_pos_left _ hu
  let n := Nat.find he
  have hn : X ≤ u*n^2 := Nat.find_spec he
  have hl : R < n := by
    by_contra! h
    exact hx.not_ge (hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _)))
  have ht : u*(n-1)^2 < X := not_le.mp (Nat.find_min he (Nat.sub_lt (by omega) (by decide)))
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (n-1) (by omega)
  refine ⟨p,hp,by omega,hn.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)),?_⟩
  apply (Nat.mul_le_mul_left u (Nat.pow_le_pow_left h₂ 2)).trans
  rw [show u*(2*(n-1))^2 = 4*(u*(n-1)^2) by ring]
  exact Nat.mul_le_mul_left _ ht.le

lemma prime_square {X : ℕ} (hx : 0 < X) : ∃ p : ℕ, p.Prime ∧ X < p^2 ∧ p^2 ≤ 4*X := by
  have he : ∃ n : ℕ, X < n^2 := ⟨X+1,(Nat.lt_succ_self _).trans_le
    (Nat.le_self_pow (by decide : 2 ≠ 0) _)⟩
  let n := Nat.find he
  have hn : X < n^2 := Nat.find_spec he
  have hl : 1 < n := by nlinarith
  have ht : (n-1)^2 ≤ X := not_lt.mp (Nat.find_min he (Nat.sub_lt (by omega) (by decide)))
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (n-1) (by omega)
  refine ⟨p,hp,hn.trans_le (Nat.pow_le_pow_left (by omega) _),?_⟩
  apply (Nat.pow_le_pow_left h₂ 2).trans
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ ht

lemma holes_short {D : Finset ℕ} {m n : ℕ} (h : m ≤ n) :
    (holes D m).card ≤ (holes D n).card :=
  card_le_card (sdiff_subset_sdiff (range_mono h) Subset.rfl)

/-- A finite index schedule of any length. Its *relative power gap* h,
rather than its length, controls the representation bound. -/
theorem index_schedule (hh : 0 < h) (r : ℕ → ℕ) (hr : ∀ i, 0 < r i)
    (hfirst : ((emptyStage h K).p^(h+1))^2 < r 0 ^ h)
    (t : ℕ) (hgap : ∀ i, i+1 < t → (4*r i)^(h+1) < r (i+1)^h) :
    ∃ X : Stage h K, (∀ a ∈ X.D, 1 ≤ a) ∧
      (∀ i < t, (holes X.D ((K+6)*r i)).card ≤ 92*r i) ∧
      (t = 0 → X.p = (emptyStage h K).p) ∧
      (∀ i, t = i+1 → X.p^2 ≤ 4*r i) := by
  induction t with
  | zero =>
    exact ⟨emptyStage h K,by simp [emptyStage],fun i hi => by omega,fun _ => rfl,
      fun i hi => by omega⟩
  | succ t ih =>
    obtain ⟨X,hx,hS,h₁,h₂⟩ := ih (fun i hi => hgap i (by omega))
    obtain ⟨q,hq,hq₁,hq₂⟩ := prime_square (hr t)
    have ht : (X.p^2)^(h+1) < r t ^ h := by
      cases t with
      | zero => rw [h₁ rfl,← pow_mul,mul_comm,pow_mul]; exact hfirst
      | succ i =>
        exact (Nat.pow_le_pow_left (h₂ i rfl) _).trans_lt (hgap i (by omega))
    have hg : X.p^(h+1) < q^h := by
      have hh' := ht.trans (Nat.pow_lt_pow_left hq₁ hh.ne')
      rw [← pow_mul,mul_comm,pow_mul,← pow_mul q,mul_comm 2 h,pow_mul] at hh'
      exact lt_of_not_ge (fun h => hh'.not_ge (Nat.pow_le_pow_left h 2))
    obtain ⟨Y,hy,hp⟩ := extend_prime X hq hg
    refine ⟨Y,?_,?_,by omega,?_⟩
    · intro a ha
      by_cases h : a < 2*Y.p^2
      · exact hx _ (hy.2.1 a ha h)
      · have := Y.positive; nlinarith
    · intro i hi
      by_cases hi' : i < t
      · exact (holes_mono hy.1 _).trans (hS i hi')
      · have he : i = t := by omega
        subst i
        have hm := hy.2.2.2
        rw [Stage.endpoint,hp] at hm
        exact (holes_short (Nat.mul_le_mul_left (K+6) hq₁.le)).trans
          (hm.trans (by linarith only [hq₂]))
    · intro i hi
      rw [hp,← Nat.succ.inj hi]
      exact hq₂

end Erdos749.Packets.Clusters
