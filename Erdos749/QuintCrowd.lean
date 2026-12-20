import Erdos749.QuintResidual

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

/-! A five-set may participate in several large rows, one for each
free singleton. This exceptional class has small weighted mass inside
each such row. The reason is the *sum* of a reflected four-set. -/

variable {X Y S T : V} {n i j m : ℕ} {a : Coin} {δ ε : ℝ} {B : Finset V}

def cores (X : V) := X.filter fun i => ∃ n, Core n (X.erase i)
def Crowded (X : V) := 2 ≤ (cores X).card
def charge (δ : ℝ) (X : V) : ℝ :=
  if X.card = 5 then (if Crowded X then 8*δ else δ) else 1

lemma weights (h : Control a δ ε) (X) : δ ≤ charge δ X ∧ charge δ X ≤ 1 := by
  have := h.pos
  have := h.small
  unfold charge
  split_ifs <;> constructor <;> linarith

lemma Core.sum (h : Core n X) : ∑ i ∈ X, i = 2*n := by
  have e := ends_sum h.1.describe.1
  rw [← h.1.describe.2] at e
  have := h.1.size
  have := h.2
  rwa [show (orbits n X).card = 2 by omega] at e

def box4 (n i v : ℕ) : V :=
  let j := 2*n - i - 2*v
  {v,n-v,j,n-j}

lemma crowd_box (g : Core n X) (hi : i ∉ X) (hc : Crowded (insert i X)) :
    ∃ v < n+1, v ∈ X ∧ n-v ∈ X ∧ n-v ≠ v ∧ X = box4 n i v := by
  have e : ∃ j ∈ cores (insert i X), j ≠ i := by
    by_contra! h
    have hu : cores (insert i X) ⊆ {i} := fun a ha => mem_singleton.mpr (h a ha)
    have := card_le_card hu
    rw [card_singleton] at this
    unfold Crowded at hc
    omega
  obtain ⟨j,hj,hji⟩ := e
  obtain ⟨hj, m, hm⟩ := mem_filter.mp hj
  have hj' : j ∈ X := (mem_insert.mp hj).resolve_left hji
  have he : 2*m+j=i+2*n := by
    rw [← hm.sum,sum_erase_add _ _ hj,sum_insert hi,g.sum]
  have hi' : i ∈ (insert i X).erase j := mem_erase.mpr ⟨hji.symm,mem_insert_self _ _⟩
  let v := m-i
  have h₀ := hm.1.1 i hi'
  have hv : v ∈ X := (mem_insert.mp (mem_erase.mp h₀.2).2).resolve_left
    (by have := hm.1.2 i hi'; omega)
  have vn := g.1.1 v hv
  have jn := g.1.1 j hj'
  have va : n-v ≠ v := by have := g.1.2 v hv; omega
  have ja : n-j ≠ j := by have := g.1.2 j hj'; omega
  have vj : v ≠ j := (mem_erase.mp h₀.2).1
  have eb : 2*n-i-2*v = j := by unfold v; omega
  have vc : n-v ≠ j := by
    intro ht
    have f : i = j := by unfold v at *; omega
    exact hji f.symm
  refine ⟨v,by omega,hv,vn.2,va,?_⟩
  unfold box4
  simp only [eb]
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset hv (insert_subset vn.2 (insert_subset hj' (singleton_subset_iff.mpr jn.2)))
  · have h₁ : v ∉ ({n-v,j,n-j} : V) := by simp only [mem_insert,mem_singleton]; omega
    have h₂ : n-v ∉ ({j,n-j} : V) := by simp only [mem_insert,mem_singleton]; omega
    rw [g.2,card_insert_of_notMem h₁,card_insert_of_notMem h₂,
      card_insert_of_notMem (by simpa using ja.symm),card_singleton]

lemma price_triple (h : Control a δ ε) (hx : X.card = 4) (hi : i ∈ X)
    (hj : j ∈ X) (hne : j ≠ i) : wt a X ≤ a.p i * a.p j * ε := by
  have hx' : j ∈ X.erase i := mem_erase.mpr ⟨hne,hj⟩
  have e : ((X.erase i).erase j).Nonempty :=
    card_pos.mp (by rw [card_erase_of_mem hx',card_erase_of_mem hi,hx]; decide)
  obtain ⟨z,hz⟩ := e
  have hu := (per_item a hz).trans (h.point _)
  rw [wt,← mul_prod_erase _ _ hi,← mul_prod_erase _ _ hx',← mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (mul_nonneg (a.pos _) (a.pos _))

lemma crowd_cost (h : Control a δ ε) (hb : ∀ F ∈ B, Core n F ∧ i ∉ F ∧
    Crowded (insert i F)) : ∑ F ∈ B, wt a F ≤ 5*ε := by
  have e (F) : ∃ v, F ∈ B → v ∈ range (n+1) ∧ F = box4 n i v ∧
      wt a F ≤ a.prob n v*ε := by
    by_cases hF : F ∈ B
    · obtain ⟨g,f,c⟩ := hb _ hF
      obtain ⟨v,hv,p,q,t,z⟩ := crowd_box g f c
      exact ⟨v,fun _ => ⟨mem_range.mpr hv,z,price_triple h g.2 p q t⟩⟩
    · exact ⟨0,fun hf => (hF hf).elim⟩
  choose v hv using e
  calc
    _ ≤ ∑ j ∈ range (n+1), a.prob n j * ε := by
      refine sum_le_sum_of_injOn v ?_ (image_subset_iff.mpr fun F hF => (hv F hF).1)
        (fun F hF => (hv _ hF).2.2)
        (fun _ _ _ => mul_nonneg (a.prob_pos _ _) h.positive.le)
      intro F hF G hG he
      rw [(hv _ hF).2.1,(hv _ hG).2.1,he]
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ h.positive.le
      have hh (i) (hi : i ≤ n) : a.prob n (n-i) = a.prob n i := by
        rw [Coin.prob,Coin.prob,Nat.sub_sub_self hi,mul_comm]
      rw [halve n _ hh]
      change 2*a.total n + _ ≤ _
      linarith [h.uniform n,(Prism.center_price a n).2,a.bound (n/2)]

end Erdos749.Moment.Quint
