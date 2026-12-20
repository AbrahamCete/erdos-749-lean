import Erdos749.VelaHarmonic

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Vela

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

  {μ β : ℝ}
  {w : Draw}

def feature (X : V) : Trace where
  z := if X = ∅ then 1 else 0
  p i := if X = {i} then 1 else 0
  q i j := if X = {i,j} ∧ i ≠ j then 1 else 0
  sym i j := by simp only [pair_comm i j,ne_comm (a:=i)]

def weight (w : Draw) (X : V) := ∏ i ∈ X, w.p i

lemma weight_nonneg (w : Draw) (X : V) : 0 ≤ weight w X := prod_nonneg fun _ _ => w.nn _

lemma first (X : V) : (feature X).z = if X.card = 0 then weight w X else 0 := by
  by_cases hx : X = ∅ <;> simp [feature,weight,hx]

lemma line (X : V) (i) :
    (feature X).p i = if i ∈ X ∧ X.card = 1 then weight w (X.erase i) else 0 := by
  by_cases h : i ∈ X ∧ X.card = 1
  · obtain ⟨j,rfl⟩ := card_eq_one.mp h.2
    have := mem_singleton.mp h.1
    simp [feature,weight,this]
  have hh : X ≠ {i} := by rintro rfl; simp at h
  simp [feature,hh,h]

lemma pair {X} (hs : X ⊆ w.S) (i) :
    (feature X).freq w i = if i ∈ X ∧ X.card = 2 then weight w (X.erase i) else 0 := by
  change w.avg (fun j => if X = {i,j} ∧ i ≠ j then 1 else 0) = _
  by_cases h : i ∈ X ∧ X.card = 2
  · obtain ⟨j,hj⟩ := card_eq_one.mp (show (X.erase i).card = 1 by
      rw [card_erase_of_mem h.1,h.2])
    have he : X = {i,j} := by rw [← hj,insert_erase h.1]
    have hn : i ≠ j := by rintro rfl; simp [he] at h
    have hm : j ∈ w.S := hs (by simp [he])
    have ht (k : ℕ) : (X = {i,k} ∧ i ≠ k) ↔ j = k := by
      refine ⟨fun ⟨hh,_⟩ => ?_,fun hg => ⟨hg ▸ he,hg ▸ hn⟩⟩
      have hh' : j ∈ ({i,k}:V) := hh ▸ (by simp [he] : j ∈ X)
      simpa [hn.symm] using hh'
    simp_rw [ht]
    rw [w.before _ hm,ite_eq_left h,hj]
    simp [weight]
  have he (j) : ¬ (X = {i,j} ∧ i ≠ j) := by
    rintro ⟨rfl,hj⟩
    exact h ⟨mem_insert_self _ _,card_pair hj⟩
  simp [he,Draw.const,h]

lemma portion (w : Draw) (k) (hs : X ⊆ w.S) :
    w.avg (fun i => if i ∈ X ∧ X.card = k then weight w (X.erase i) else 0) =
      if X.card = k then (k:ℝ) * weight w X else 0 := by
  by_cases hh : X.card = k
  · subst k
    simp only [Draw.avg,and_true,mul_ite,mul_zero,ite_true]
    rw [← sum_filter,show w.S.filter (· ∈ X) = X by ext i; simp; exact fun h => hs h]
    exact (sum_congr rfl fun _ hi => mul_prod_erase X w.p hi).trans (by simp [weight])
  simp [hh,Draw.const]

lemma one_mean (hs : X ⊆ w.S) :
    (feature X).mean w = if X.card = 1 then weight w X else 0 := by
  unfold Trace.mean
  rw [show (feature X).p = _ from funext (line (w:=w) X),portion w 1 hs]
  simp

lemma two_mean (hs : X ⊆ w.S) :
    (feature X).duo w = if X.card = 2 then weight w X else 0 := by
  change w.avg ((feature X).freq w) / 2 = _
  rw [show (feature X).freq w = _ from funext (pair hs),portion w 2 hs]
  split <;> norm_num

end Erdos749.Moment.Vela
