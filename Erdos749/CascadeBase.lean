import Erdos749.CascadeStock

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

variable {p D : ℕ} {s : State} {R : Row p}

lemma Clock.base (c : Clock) (he : 5 ≤ c.e) (hl : c.start ≤ s.L)
    (hg : 1 ≤ s.g) (hq : ∀ k l, Mixed s k l → c.Quiet k l R) :
    Stock s R (c.bottom s R) c.e c.h 3 0 2 := by
  constructor
  · exact fun k _ v hv => c.small k v (c.bottom_sub _ _ _ hv)
  · exact fun _ hk => c.bottom_size he hl hk hq
  · exact fun k _ => (card_le_card (c.bottom_sub _ _ _)).trans (c.upper k)
  · intro k hk x hx
    have hh : pairs (c.bottom s R) k k ⊆ c.words k ×ˢ c.words k :=
      product_subset_product (c.bottom_sub _ _ _) (c.bottom_sub _ _ _)
    have h : 2 ≤ k := by
      have := hl.trans hk.1
      unfold Clock.start Tagged.Scheme.start at this
      omega
    have hs : fibre R k k (pairs (c.bottom s R) k k) x ⊆ {x,x.swap} := by
      intro y hy
      obtain ⟨hy,he⟩ := mem_filter.mp hy
      simpa only [mem_insert,mem_singleton] using c.diagonal h (hh hy) (hh hx) he.1.symm
    exact (card_le_card hs).trans ((card_insert_le _ _).trans (by simp))
  · exact fun _ _ hkl _ hx => (c.bottom_one hkl hx).trans hg
  · intro k l hkl v hv
    calc
      _ = ∑ _u ∈ c.bottom s R k, 1 := by
        apply sum_congr rfl
        intro u hu
        have h := c.bottom_one (R := R) (x := (u,v)) hkl (mem_product.mpr ⟨hu,hv⟩)
        simp [mass,weight,Nat.sub_eq_zero_of_le h]
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,mul_one,add_zero]
        exact (card_le_card (c.bottom_sub _ _ _)).trans (c.upper k)

def Excellent (s : State) (D : ℕ) (d : Level) (R : Row p) :=
  ∀ k l, Mixed s k l → d.Uniform D k l R

/-- Two full-pool conditions and bottom erasure are simultaneous, not
three independently drawn shears. -/
theorem first_stage [Fact p.Prime] (a b : Level) (c : Clock)
    (hp : 2^D ≤ p) (ha : a.H ≤ D) (hb : b.H ≤ D) (hc : c.h ≤ D)
    (he : 5 ≤ c.e) (hl : c.start ≤ s.L) (hg : 1 ≤ s.g)
    (hr : deadline p D ≤ s.L)
    (ht : ∀ k l, Mixed s k l → c.Active k l → c.BottomRate D k l) :
    ∃ R : Row p, Excellent s D a R ∧ Excellent s D b R ∧
      Stock s R (c.bottom s R) c.e c.h 3 0 2 := by
  let F := fun k l (w : Draw p s.N) =>
    a.Uniform D k l (extend w) ∧ b.Uniform D k l (extend w) ∧ c.Quiet k l (extend w)
  have h₀ : 1 ≤ s.L := by unfold deadline at hr; omega
  have hh : ∀ k ≥ s.L, k ≤ s.N → ∀ l ∈ Ico s.L k,
      Risk (space p s.N) (2^(2*k)) (F k l) := by
    intro k hk hN l h
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp h
    have hu : 2*(2*2^(2*k)) ≤ 2^(4*k) := by
      rw [mul_comm 2 (2^_),← pow_succ,mul_comm,← pow_succ]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    exact Risk.and ((a.good hp ha hN h₂.le (hr.trans hk)).shrink (by omega))
      (Risk.and ((b.good hp hb hN h₂.le (hr.trans hk)).shrink hu)
        ((c.budget hN hp hc h₂ (ht _ _ ⟨h₁,h₂,hN⟩)).shrink hu))
  obtain ⟨w,_,hw⟩ := lottery (F := F) (show (space p s.N).Nonempty from univ_nonempty) h₀ hh
  have hf (k l) (h : Mixed s k l) := hw k h.left.1 h.left.2 l (mem_Ico.mpr ⟨h.1,h.2.1⟩)
  exact ⟨extend w,fun k l h => (hf k l h).1,fun k l h => (hf k l h).2.1,
    c.base he hl hg (fun k l h => (hf k l h).2.2)⟩

end Erdos749.Cascade
