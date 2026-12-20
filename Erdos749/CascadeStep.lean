import Erdos749.CascadeCosts

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

namespace Level

variable (d : Level) {p k l f t cap D : ℕ} [Fact p.Prime] {R : Row p}
    {s : State} {X : Book} {τ : Deal} {v : Word}

lemma inactive_cost (h : Stock s R X d.r d.b f t cap) (hp : 2*d.A < p)
    (hkl : Mixed s k l) (ha : ¬d.c.Active k l) (hv : v ∈ d.batch X τ l) :
    conditional s R (d.batch X τ) k l v ≤ 2^((d.R+(t+24))*k) := by
  let G := fun x : Link => mass R X s.g (power s.w k l) k l (x.2,d.tail τ l v)
  calc
    _ ≤ ∑ x ∈ d.c.words k ×ˢ X k, G x := by
      apply sum_le_sum_of_injOn (fun u => (d.lead u,d.tail τ k u))
        _ _ _ (fun _ _ _ => Nat.zero_le _)
      · intro u hu y hy he
        exact d.tail_inj hu hy (Prod.mk.inj he).1 (Prod.mk.inj he).2
      · intro x hx
        obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
        obtain ⟨hu,hh⟩ := mem_filter.mp hu
        exact mem_product.mpr ⟨(d.pool_info hu).1,hh.1⟩
      · intro u hu
        exact weight_le (power_pos _ _ _) (d.inactive hp hkl.2.1 ha
          (x := (u,v)) (mem_product.mpr ⟨hu,hv⟩))
    _ ≤ 2^(d.c.e*k)*2^((d.r+t)*k) := by
      rw [sum_product]
      calc
        _ ≤ ∑ _u ∈ d.c.words k, 2^((d.r+t)*k) :=
          sum_le_sum fun _ _ => h.cost k l hkl _ (mem_filter.mp hv).2.1
        _ ≤ _ := by
          rw [sum_const,smul_eq_mul]
          exact Nat.mul_le_mul_right _ (d.c.upper _)
    _ ≤ _ := by
      rw [← pow_add,← add_mul]
      apply Nat.pow_le_pow_right (by decide)
      apply Nat.mul_le_mul_right
      unfold Level.R; omega

lemma after_cuts (h : Stock s R X d.r d.b f t cap) (hp : 2*d.A < p)
    (hkl : Mixed s k l) (hv : v ∈ d.trim s R (d.batch X τ) t l) :
    conditional s R (d.trim s R (d.batch X τ) t) k l v ≤ 2^((d.R+(t+24))*k) := by
  obtain ⟨hv,hn⟩ := mem_sdiff.mp hv
  apply le_trans (b := conditional s R (d.batch X τ) k l v)
  · unfold conditional
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (d.trim_sub s R (d.batch X τ) t k) (fun _ _ _ => Nat.zero_le _))
    exact sum_le_sum fun u _ => weight_le (power_pos s.w k l)
      (freq_sub (x := (u,v)) (d.trim_sub s R (d.batch X τ) t k)
        (d.trim_sub s R (d.batch X τ) t l))
  by_cases ha : d.c.Active k l
  · by_contra! hh
    apply hn
    apply mem_union_right
    refine mem_biUnion.mpr ⟨k,mem_Ico.mpr ⟨hkl.2.1,Nat.lt_succ_iff.mpr hkl.2.2⟩,?_⟩
    simp only [ha,↓reduceIte]
    exact mem_filter.mpr ⟨hv,hh⟩
  · exact d.inactive_cost h hp hkl ha hv

lemma after_mixed (h : Stock s R X d.r d.b f t cap) (hp : 2*d.A < p)
    (hkl : Mixed s k l) {x : Link} (hx : x ∈ pairs (d.trim s R (d.batch X τ) t) k l) :
    freq R (d.trim s R (d.batch X τ) t) k l x ≤ s.g := by
  apply le_trans (freq_sub (d.trim_sub _ _ _ _ _) (d.trim_sub _ _ _ _ _))
  have he : x ∈ pairs (d.batch X τ) k l :=
    product_subset_product (d.trim_sub _ _ _ _ _) (d.trim_sub _ _ _ _ _) hx
  by_cases ha : d.c.Active k l
  · by_contra! hh
    apply (mem_sdiff.mp (mem_product.mp hx).1).2
    apply mem_union_left
    refine mem_biUnion.mpr ⟨l,mem_Ico.mpr ⟨hkl.1,hkl.2.1⟩,?_⟩
    simp only [ha,↓reduceIte]
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨he,hh⟩,rfl⟩
  · exact (d.inactive hp hkl.2.1 ha he).trans
      (h.mixed k l hkl _ (d.tails_mem (d.pairs_info.mp he).2))

/-- The layer step. The cap for equal lengths doubles; the cap for
strictly unequal lengths stays at g. -/
theorem step (h : Stock s R X d.r d.b f t cap) (hp : 2*d.A < p)
    (hl : d.c.start ≤ s.L) (hg : s.g ≤ s.L) (hf : f+5 ≤ 18)
    (hr : f ≤ d.r) (hc : 6 ≤ d.c.e)
    (hw : ∀ k l, Mixed s k l → d.c.Active k l → Balance s d.R f t k l)
    (ht : ∀ k l, Mixed s k l → d.c.Active k l → d.Pay D t s k l)
    (hu : Excellent s D d R) :
    ∃ Y, Stock s R Y d.R d.H (f+3) (t+24) (2*cap) := by
  have hL : 2 ≤ s.L := by unfold Clock.start Tagged.Scheme.start at hl; omega
  obtain ⟨τ,hτ,hb⟩ := d.draw h hp hg (by omega) ht hu
  let Y := d.batch X τ
  let Z := d.trim s R Y t
  refine ⟨Z,?_,?_,?_,?_,?_,?_⟩
  · exact fun k _ u hh => d.small k u (d.batch_sub _ _ _ (d.trim_sub _ _ _ _ _ hh))
  · exact fun _ hk => d.retained h hl hf hr hc hk hτ hw hb
  · intro k hk
    apply (card_le_card (d.trim_sub s R Y t k)).trans
    unfold Y
    rw [d.batch_size hτ hk.2 (h.small k hk),Level.R,add_mul,pow_add]
    exact Nat.mul_le_mul (d.c.upper _) (h.upper _ hk)
  · intro k hk x hx
    apply le_trans (freq_sub (d.trim_sub s R Y t k) (d.trim_sub s R Y t k))
    exact d.diagonal hp (hL.trans hk.1)
      (product_subset_product (d.trim_sub _ _ _ _ _) (d.trim_sub _ _ _ _ _) hx) (h.diag k hk)
  · exact fun _ _ hkl _ hx => d.after_mixed h hp hkl hx
  · exact fun _ _ hkl _ hv => d.after_cuts h hp hkl hv

end Level

end Erdos749.Cascade
