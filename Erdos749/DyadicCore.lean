import Erdos749.DyadicSchedule

open Finset Real Filter Erdos749.Packets AdditiveCombinatorics
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Dyadic
open Erdos749.Cube

open Erdos749.Projection
variable {x : ℕ → ℕ} {S T : Finset ℕ} {a b i j m n : ℕ}

/-!
Distinct odd cores always give distinct elements in the active shell.
The output itself recovers its support by divisibility.
-/

theorem normalize_core (hx : Supply x) (hs : S ∈ stage x n) :
    ∃ b : ℕ, 2^n ≤ 2^b*(∏ i ∈ S, x i) ∧ 2^b*(∏ i ∈ S, x i) < 2^(n+1) := by
  let u := ∏ i ∈ S, x i
  have hp : 1 ≤ u := prod_pos fun i _ => (hx.prime i).pos
  obtain ⟨m,hm,hu⟩ := exists_nat_pow_near hp (by decide : 1 < 2)
  have he : m ≤ n := by
    by_contra! h
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) h).not_ge (hm.trans (stage_height hs))
  refine ⟨n-m,?_,?_⟩
  · have := Nat.mul_le_mul_left (2^(n-m)) hm
    rwa [← pow_add,Nat.sub_add_cancel he] at this
  · have := Nat.mul_lt_mul_of_pos_left hu (show 0 < 2^(n-m) by positivity)
    rwa [← pow_add,← add_assoc,Nat.sub_add_cancel he] at this

lemma core_readout (hx : Supply x) (b : ℕ) :
    x i ∣ 2^b*(∏ j ∈ S, x j) ↔ i ∈ S := by
  constructor
  · intro hi
    rcases (hx.prime i).dvd_or_dvd hi with h|h
    · exact ((hx.large i).not_ge (Nat.le_of_dvd (by decide) ((hx.prime i).dvd_of_dvd_pow h))).elim
    obtain ⟨j,hj,hij⟩ := ((Nat.prime_iff.mp (hx.prime i)).dvd_finsetProd_iff _).mp h
    have := hx.separate ((Nat.prime_dvd_prime_iff_eq (hx.prime i) (hx.prime j)).mp hij)
    exact this.symm ▸ hj
  · exact fun hi => dvd_mul_of_dvd_right (dvd_prod_of_mem x hi) _

theorem shell_size (hx : Supply x) (n : ℕ) :
    (stage x n).card ≤ ((levels (path x) 2 (n+1)).filter (fun u => 2^n ≤ u)).card := by
  apply card_le_card_of_surjOn (fun u : ℕ => (range n).filter (fun i => x i ∣ u))
  intro S hs
  obtain ⟨b,hl,hu⟩ := normalize_core hx hs
  refine ⟨_,mem_filter.mpr ⟨mem_box.mpr ⟨hu,n,hl,S,hs,b,rfl⟩,hl⟩,?_⟩
  ext i
  exact mem_filter.trans ((and_congr_right' (core_readout hx b)).trans
    (and_iff_right_of_imp fun hi => (mem_stage.mp hs).1 hi))

end Erdos749.Dyadic
