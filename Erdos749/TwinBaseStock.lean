import Erdos749.TwinBasePrune

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade.TwinBase

/-! The two-link allowance on the inactive band costs no weighted
mass. On the active band each retained auxiliary link is unique. -/

variable {k l p D : ℕ} {s : State} {R : Row p} (d : Level) (c : Clock)

lemma build (he : 5 ≤ c.e) (hl : c.start ≤ s.L) (hd : 4*c.h+16 ≤ s.L)
    (hg : 2 ≤ s.g) (hp : 2^c.h*2^c.h*2 ≤ p)
    (hw : ∀ k l, Mixed s k l → ¬d.c.Active k l → s.w k l = 0)
    (hq : ∀ k l, Mixed s k l → Calm d c k l R) :
    ∃ X, Stock s R X c.e c.h 4 0 2 := by
  choose! X hX hn hf using fun k (hk : Period s k) => round d c he hl hd hk hq
  have hs (k) (hk : Period s k) : X k ⊆ c.words k :=
    fun _ hu => (mem_sdiff.mp (hX _ hk hu)).1
  have small (k) (hk : Period s k) : Small k c.h (X k) :=
    fun v hv => c.small k v (hs k hk hv)
  have mix (k l) (hkl : Mixed s k l) (x) (hx : x ∈ pairs X k l) :
      freq R X k l x ≤ 1 ∨ (freq R X k l x ≤ 2 ∧ s.w k l = 0) := by
    have hh : pairs X k l ⊆ c.words k ×ˢ c.words l :=
      product_subset_product (hs _ hkl.left) (hs _ hkl.right)
    have ht : x ∉ marks d c R k l := by
      intro hx'
      exact (mem_sdiff.mp (hX _ hkl.left (mem_product.mp hx).1)).2
        (mem_biUnion.mpr ⟨l,mem_Ico.mpr ⟨hkl.1,hkl.2.1⟩,mem_image.mpr ⟨x,hx',rfl⟩⟩)
    by_cases ha : d.c.Active k l
    · left
      rw [marks,ite_eq_left ha] at ht
      apply card_le_one.mpr
      have h (y) (hy : y ∈ fibre R k l (pairs X k l) x) : x = y := by
        obtain ⟨hy,he⟩ := mem_filter.mp hy
        exact by_contra fun hn => ht (mem_filter.mpr ⟨hh hx,y,hh hy,he,hn⟩)
      exact fun y hy z hz => (h y hy).symm.trans (h z hz)
    · rw [marks,ite_eq_right ha] at ht
      refine Or.inr ⟨no_triple hh (fun y hy => small l hkl.right y.2 (mem_product.mp hy).2)
        (fun y hy => hf _ hkl.right _ (mem_product.mp hx).2 _ (mem_product.mp hy).2)
        ?_ hp hx ht,hw _ _ hkl ha⟩
      intro y hy z hz he hh'
      have h₀ : 2^c.h ≤ p := le_trans (by
        have h : 0 < 2^c.h := by positivity
        exact le_trans (Nat.le_mul_of_pos_right _ h) (Nat.le_mul_of_pos_right _ (by decide))) hp
      refine same_inj h₀ (small _ hkl.left _ (mem_product.mp hy).1)
        (small _ hkl.left _ (mem_product.mp hz).1) (small _ hkl.right _ (mem_product.mp hy).2)
        (small _ hkl.right _ (mem_product.mp hz).2) he fun i hi => ?_
      have ht' := he.1 i hi
      rw [hh'] at ht'
      exact Nat.add_right_cancel ht'
  refine ⟨X,small,hn,fun k hk => (card_le_card (hs _ hk)).trans (c.upper k),?_,?_,?_⟩
  · intro k hk x hx
    have hh : pairs X k k ⊆ c.words k ×ˢ c.words k :=
      product_subset_product (hs _ hk) (hs _ hk)
    have h : 2 ≤ k := by
      have := hl.trans hk.1
      unfold Clock.start Tagged.Scheme.start at this
      omega
    have hsub : fibre R k k (pairs X k k) x ⊆ {x,x.swap} := by
      intro y hy
      obtain ⟨hy,he'⟩ := mem_filter.mp hy
      simpa only [mem_insert,mem_singleton] using c.diagonal h (hh hy) (hh hx) he'.1.symm
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by simp))
  · intro k l hkl x hx
    have := mix _ _ hkl _ hx
    omega
  · intro k l hkl v hv
    calc
      _ = ∑ _u ∈ X k, 1 := by
        apply sum_congr rfl
        intro u hu
        rcases mix _ _ hkl (u,v) (mem_product.mpr ⟨hu,hv⟩) with h|⟨_,h⟩
        · simp [mass,weight,Nat.sub_eq_zero_of_le h]
        · simp [mass,weight,power,h]
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,mul_one,add_zero]
        exact (card_le_card (hs _ hkl.left)).trans (c.upper k)

theorem ensure [Fact p.Prime] (hp : 2^D ≤ p) (ha : d.H ≤ D) (hc : 2*c.h+1 ≤ D)
    (he : 5 ≤ c.e) (hl : c.start ≤ s.L) (hd : 4*c.h+16 ≤ s.L) (hg : 2 ≤ s.g)
    (hr : deadline p D ≤ s.L)
    (hw : ∀ k l, Mixed s k l → ¬d.c.Active k l → s.w k l = 0)
    (ht : ∀ k l, Mixed s k l → d.c.Active k l → c.Active k l → c.BottomRate D k l)
    (hu : ∀ k l, Mixed s k l → ¬d.c.Active k l → c.Active k l → TwoRate c D k l) :
    ∃ (R : Row p), ∃ X, Excellent s D d R ∧ Stock s R X c.e c.h 4 0 2 := by
  let F := fun k l (w : Draw p s.N) =>
    d.Uniform D k l (extend w) ∧ Calm d c k l (extend w)
  have h₀ : 1 ≤ s.L := by unfold deadline at hr; omega
  have hh : ∀ k ≥ s.L, k ≤ s.N → ∀ l ∈ Ico s.L k,
      Risk (space p s.N) (2^(2*k)) (F k l) := by
    intro k hk hN l h
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp h
    have hv : 2*2^(2*k) ≤ 2^(4*k) := by
      rw [mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    refine Risk.and ((d.good hp ha hN h₂.le (hr.trans hk)).shrink hv) (Risk.shrink ?_ hv)
    by_cases hj : d.c.Active k l
    · simp only [Calm,marks,ite_eq_left hj]
      exact c.budget hN hp (by omega) h₂ (ht _ _ ⟨h₁,h₂,hN⟩ hj)
    · simp only [Calm,marks,ite_eq_right hj]
      exact budget c hN hp (by omega) h₂ (hu _ _ ⟨h₁,h₂,hN⟩ hj)
  obtain ⟨w,_,hw'⟩ := lottery (F := F) (show (space p s.N).Nonempty from univ_nonempty) h₀ hh
  have hf (k l) (h : Mixed s k l) := hw' k h.left.1 h.left.2 l (mem_Ico.mpr ⟨h.1,h.2.1⟩)
  have hh' : 2^c.h*2^c.h*2 ≤ p := by
    rw [← pow_add,← pow_succ]
    exact (Nat.pow_le_pow_right (by decide) (by omega : c.h+c.h+1 ≤ D)).trans hp
  obtain ⟨X,hX⟩ := build d c he hl hd hg hh' hw (fun k l h => (hf k l h).2)
  exact ⟨extend w,X,fun k l h => (hf k l h).1,hX⟩

end Erdos749.Cascade.TwinBase
