import Erdos749.QuintCoefficients

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

/-! The cap-eight ideal in degree ten has one extra case:
four strict pairs and a diagonal, times an unrelated bit. Cancelling
this coefficient costs little. The extra bit is determined by three
old vertices unless the cancellation is already automatic. -/

variable {X Y S T A : V} {n i : ℕ} {a : Coin} {δ ε : ℝ} {B : Finset V}

def shadow (X : V) :=
  X.biUnion fun i => X.biUnion fun j => X.biUnion fun k => ({i+j-k,(i+j)/2} : V)

lemma shadow_size (hX : X.card = 9) : (shadow X).card ≤ 1458 := by
  have he (i j k : ℕ) : ({i+j-k,(i+j)/2}:V).card ≤ 2 :=
    (card_insert_le _ _).trans (by simp)
  have f (i j) : (X.biUnion fun k => ({i+j-k,(i+j)/2}:V)).card ≤ 18 :=
    card_biUnion_le.trans ((sum_le_sum fun k _ => he i j k).trans (by simp [hX]))
  have g (i) : (X.biUnion fun j => X.biUnion fun k => ({i+j-k,(i+j)/2}:V)).card ≤ 162 :=
    card_biUnion_le.trans ((sum_le_sum fun j _ => f i j).trans (by simp [hX]))
  exact card_biUnion_le.trans ((sum_le_sum fun i _ => g i).trans (by simp [hX]))

lemma shadow_mem (h : Mirror T) (ht : 8 ≤ T.card) (hs : T ⊆ X) (hi : i ∈ T) :
    i ∈ shadow (X.erase i) := by
  obtain ⟨m,hm⟩ := h
  have hn : ¬ T ⊆ {i,m-i} := by
    intro g
    have := (card_le_card g).trans (card_insert_le _ _)
    rw [card_singleton] at this
    omega
  obtain ⟨j,hj,hg⟩ := not_subset.mp hn
  simp only [mem_insert,mem_singleton,not_or] at hg
  have hp := hm _ hj
  have hq := hm _ hi
  have h₁ : j ∈ X.erase i := mem_erase.mpr ⟨hg.1,hs hj⟩
  have h₂ : m-j ∈ X.erase i := mem_erase.mpr ⟨by omega,hs hp.2⟩
  unfold shadow
  refine mem_biUnion.mpr ⟨j,h₁,mem_biUnion.mpr ⟨m-j,h₂,?_⟩⟩
  by_cases hh : m-i = i
  · exact mem_biUnion.mpr ⟨j,h₁,mem_insert_of_mem (mem_singleton.mpr (by omega))⟩
  exact mem_biUnion.mpr ⟨m-i,mem_erase.mpr ⟨hh,hs hq.2⟩,mem_insert.mpr (.inl (by omega))⟩

def fine (X : V) : ℝ :=
  if X.card = 10 ∧ ∃ i ∈ X, Mirror (X.erase i) then -(∑ T ∈ X.powerset, coeff T) else 0

lemma fine_cases (h : fine X ≠ 0) : X.card = 10 ∧
    ∃ i ∈ X, Mirror (X.erase i) ∧ i ∈ shadow (X.erase i) := by
  rw [fine] at h
  split_ifs at h with hc
  · obtain ⟨hx,i,hi,hu⟩ := hc
    have ht : (X.erase i).card = 9 := by rw [card_erase_of_mem hi,hx]
    have zero {U : V} (hg : Mirror U) (hv : U.card = 9 ∨ U.card = 10) :
        ∑ T ∈ U.powerset, coeff T = 0 := by
      let b : Coin := ⟨fun _ => 1,fun _ => zero_le_one,fun _ => le_rfl⟩
      simpa [kernel,wt,b] using forbidden b hg hv
    refine ⟨hx,i,hi,hu,?_⟩
    by_contra hn
    have he : (X.erase i).powerset ⊆ X.powerset := powerset_mono.mpr (erase_subset _ _)
    have hw : (∑ T ∈ (X.erase i).powerset, coeff T) = ∑ T ∈ X.powerset, coeff T := by
      refine sum_subset he fun T ht hg => ?_
      have hs := mem_powerset.mp ht
      have hh : i ∈ T := by
        by_contra hn'
        exact hg (mem_powerset.mpr (fun x hx' =>
          mem_erase.mpr ⟨fun q => hn' (q ▸ hx'),hs hx'⟩))
      have hb : bump T = 0 := by
        by_contra hh'
        exact hn (shadow_mem (bump_mem hh').2.2 (bump_mem hh').1 hs hh)
      simp [coeff,hb,ne_empty_of_mem hh]
    exact h (by rw [← hw,zero hu (.inl ht),neg_zero])
  · contradiction

lemma fine_small (h : X.card < 10) : fine X = 0 := by
  by_contra g
  exact h.ne (fine_cases g).1

lemma fine_bound (X) : |fine X| ≤ 1100000000 := by
  unfold fine
  split
  next h =>
    rw [abs_neg,coeff_sum]
    have hh := ceiling (X := X) bump_bound
    rw [h.1] at hh
    apply (abs_add_le _ _).trans
    norm_num at hh ⊢
    linarith
  · norm_num

end Erdos749.Moment.Quint
