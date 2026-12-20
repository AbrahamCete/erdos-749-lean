import Erdos749.MosaicPatch

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-!
Compatibility with the cap-eight moment matrix through degree eight
and with the actual pattern of every single target.
-/

variable {a : Coin} {X Y S T F : V} {n i j m R L : ℕ}

lemma reps_small (X : V) (n) : Quint.reps n X ⊆ X :=
  fun _ hi => (mem_filter.mp hi).2.1

lemma no_more (X : V) (n) : r X n ≤ X.card :=
  (Quint.reps_card X n).symm.le.trans (card_le_card (reps_small X n))

lemma full : r X n = X.card ↔ Quint.Sym n X := by
  rw [r,← Quint.reps_card]
  constructor
  · intro h
    have hg := eq_of_subset_of_card_le (reps_small X n) h.ge
    intro i hi
    obtain ⟨hb,_,hm⟩ := mem_filter.mp (show i ∈ Quint.reps n X by rwa [hg])
    exact ⟨Nat.lt_succ_iff.mp (mem_range.mp hb),hm⟩
  intro h
  exact congrArg card (Subset.antisymm (reps_small X n) fun i hi =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_iff.mpr (h i hi).1),hi,(h i hi).2⟩)

lemma small_mass (h : X.card ≤ 8) :
    mass X = if Balanced X then 1/2 else 1 := by
  split
  next b =>
    obtain ⟨hc,n,hn⟩ := Quint.balanced_iff.mp b
    have hg : r X n = 8 := (full.mpr hn).trans hc
    have hv := rpos (show 0 < r X n by omega)
    rw [mass,prod_eq_single_of_mem n hv,hg]
    · norm_num [shade]
    intro m _ hm
    have he := no_more X m
    have hh : r X m ≠ X.card :=
      fun g => hm ((full.mp g).unique hn (card_pos.mp (by omega)))
    exact ite_eq_left (by omega)
  next b =>
    apply prod_eq_one
    intro m _
    have he := no_more X m
    have hh : r X m < 8 := by
      by_contra ht
      exact b (Quint.balanced_iff.mpr ⟨by omega,m,full.mp (by omega)⟩)
    exact ite_eq_left hh

lemma same (a : Coin) (hr : 8 ≤ R) (hx : X.card ≤ 8) :
    kernel a R X = Octa.kernel a X := by
  rw [kernel,ite_eq_left (hx.trans hr),small_mass hx,Octa.kernel]
  split <;> ring

lemma like (a : Coin) (hr : 8 ≤ R) (L) :
    Quint.Like a L (E a R (range L)) := by
  refine ⟨cong a,fun {T} ht => ?_⟩
  by_cases hh : T ⊆ range L
  · rw [read a hh,same a hr ht,Octa.read a hh]
  have he (F : V) (hF : F ⊆ range L) : Marked.test T F = (0:M) F :=
    ite_eq_right (fun g => hh (Subset.trans g hF))
  rw [cong a he,Octa.cong a he,map_zero,map_zero]

lemma same_pattern (a : Coin) (hr : 8 ≤ R) (n L) (hx : X ⊆ range (n+1)) :
    E a R (range L) (Marked.test X ∘ Quint.reps n) =
      Quint.psi a (range L) (Marked.test X ∘ Quint.reps n) := by
  by_cases hc : (ends n X).card ≤ 8
  · rw [Quint.read_reps hx,(like a hr L).small hc,(Quint.like a L).small hc]
  have hg (F : V) (_ : F ⊆ range L) (hf : Safe F) :
      (Marked.test X ∘ Quint.reps n) F = (0:M) F := by
    rw [Quint.read_reps hx]
    apply ite_eq_right
    intro h
    exact hc ((full.mpr (Quint.sym_ends hx)).symm.le.trans ((rmono h n).trans (hf n)))
  rw [restrict a hg,Quint.restrict a (fun F hF hs => hg F hF hs.2),map_zero,map_zero]

lemma same_event (a : Coin) (hr : 8 ≤ R) (n L) (q : M) :
    E a R (range L) (q ∘ Quint.reps n) = Quint.psi a (range L) (q ∘ Quint.reps n) := by
  have he : q ∘ Quint.reps n =
      ∑ X ∈ (range (n+1)).powerset, q X • (fun F => if X = Quint.reps n F then (1:ℝ) else 0) := by
    ext F
    simp [Finset.sum_apply,mul_ite,Quint.reps_subset]
  rw [he,map_sum,map_sum]
  refine sum_congr rfl fun X _ => ?_
  rw [map_smul,map_smul,Quint.expand_atom,map_sum,map_sum]
  congr 1
  refine sum_congr rfl fun T ht => ?_
  rw [map_smul,map_smul,same_pattern a hr n L (mem_powerset.mp (mem_filter.mp ht).1)]

lemma same_hole (a : Coin) (hr : 8 ≤ R) (n L) :
    E a R (range L) (Exposure.miss n) = Quint.psi a (range L) (Exposure.miss n) := by
  have hh : Exposure.miss n = (fun X => if X.card = 0 then (1:ℝ) else 0) ∘ Quint.reps n := by
    ext F
    simp only [Function.comp_apply,Quint.reps_card,Exposure.miss]
  rw [hh,same_event a hr]

end Erdos749.Moment.Mosaic
