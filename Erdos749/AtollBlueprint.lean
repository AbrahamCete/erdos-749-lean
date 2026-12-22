import Erdos749.AtollReserve

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Atoll
open Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {P : Finset ℕ} (e : Register t n)

lemma census_repeat (I : Finset (Fin n)) (r : ℕ) (i : Fin n) :
    census (List.replicate r I) i = if i ∈ I then 2*r else 0 := by
  induction r with
  | zero => simp [census]
  | succ r ih =>
    rw [List.replicate_succ,census_cnt,ih]
    split <;> omega

lemma census_uniform (e : Register t n) (r : ℕ) (i : Fin n) :
    census ((List.replicate r t).map (island e)) i = 2*r := by
  rw [List.map_replicate,island_full,census_repeat,ite_eq_left (mem_univ _)]

lemma census_extra (u : Fin n → ℕ) : ∃ L : Layout n, ∀ i, census L i = 2*u i := by
  suffices hh : ∀ F : Finset (Fin n), ∃ L : Layout n, ∀ i,
      census L i = if i ∈ F then 2*u i else 0 by
    obtain ⟨L,hL⟩ := hh univ
    exact ⟨L,by simpa using hL⟩
  intro F
  induction F using Finset.induction_on with
  | empty => exact ⟨[],by simp [census]⟩
  | @insert j F hj ih =>
    obtain ⟨L,hL⟩ := ih
    refine ⟨List.replicate (u j) {j} ++ L,?_⟩
    intro i
    rw [census_append,census_repeat,hL]
    by_cases h : i = j <;> simp [h,hj]

theorem census_primes (ht : 0 < t) (hd : ∀ p ∈ P, p ∣ t) (h : Large k P) :
    ∃ J : List ℕ, (∀ j ∈ J, Eligible k t j) ∧
      ∀ i, census (J.map (island e)) i = 2*count e P i := by
  induction P using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp [census,count]⟩
  | @insert p P hp ih =>
    obtain ⟨J,hh,hc⟩ := ih (fun q hq => hd _ (mem_insert_of_mem hq))
      (fun q hq => h q (mem_insert_of_mem hq))
    have dp := hd _ (mem_insert_self ..)
    have hq := (h _ (mem_insert_self ..)).1.pos
    refine ⟨t/p :: J,?_,?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact ⟨Nat.div_pos (Nat.le_of_dvd ht dp) hq,Nat.div_dvd_of_dvd dp,
          (Nat.mul_le_mul_right _ (h _ (mem_insert_self ..)).2).trans_eq
            (Nat.mul_div_cancel' dp)⟩
      · exact hh _ hj
    intro i
    simp only [List.map_cons,census_cnt,hc,includes,count,filter_insert]
    by_cases hi : (e i).val ∣ t/p
    · simp [hi,hp];omega
    · simp [hi]

structure Plan (k t r : ℕ) (e : Register t n) (J : List ℕ) (I O : Layout n) : Prop where
  eligible : ∀ j ∈ J, Eligible k t j
  balanced : census (J.map (island e)++I) =
    census ((List.replicate r t).map (island e)++O)
  low : 2*k*cost e (census I) ≤ t*r
  high : 2*k*cost e (census O) ≤ t*r

end Erdos749.Atoll
