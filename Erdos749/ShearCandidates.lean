import Erdos749.ShearSaving

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Shear

/-! The raw candidate list for three representations with fixed
shell indices. Only integer products in a short interval can occur. -/

abbrev Links := ℕ × ℕ
abbrev Triple := Links × Links × Links

def labels (k l : ℕ) := shell k ×ˢ shell l

def mates (k l : ℕ) (u : Links) :=
  (labels k l).filter fun v => aligned l u.1 u.2 v.1 v.2

def different (T : Triple) :=
  T.1.2 ≠ T.2.1.2 ∧ T.1.2 ≠ T.2.2.2 ∧ T.2.1.2 ≠ T.2.2.2

def candidates (k l : ℕ) : Finset Triple :=
  ((labels k l).biUnion fun u => ({u} : Finset Links) ×ˢ (mates k l u ×ˢ mates k l u)).filter
    different

variable {k l N : ℕ} {u v w : Links}

lemma candidate_iff :
    (u,v,w) ∈ candidates k l ↔
      u ∈ labels k l ∧ v ∈ mates k l u ∧ w ∈ mates k l u ∧ different (u,v,w) := by
  simp only [candidates, mem_filter, mem_biUnion, mem_product, mem_singleton]
  constructor
  · rintro ⟨⟨a,ha,he,hv,hw⟩,hd⟩
    change u = a at he
    subst a
    exact ⟨ha,hv,hw,hd⟩
  · rintro ⟨hu,hv,hw,hd⟩
    exact ⟨⟨u,hu,rfl,hv,hw⟩,hd⟩

lemma shell_size (hk : 256 ≤ k) : (shell k).card ≤ roof k := by
  have he : shell k ⊆ Icc 1 (roof k) := fun p hp => mem_Icc.mpr
    ⟨((selected hk).prime _ hp).pos,(selected hk).size _ hp⟩
  simpa [Nat.card_Icc] using card_le_card he

lemma swapped (hk : 256 ≤ k) (hl : 256 ≤ l) (hu : u ∈ labels k l) (hv : v ∈ labels k l)
    (he : u.1*u.2 = v.1*v.2) : u = v ∨ u = (v.2,v.1) := by
  obtain ⟨hp,hq⟩ := mem_product.mp hu
  obtain ⟨ha,hb⟩ := mem_product.mp hv
  have h₁ := (selected hk).prime _ hp
  have h₂ := (selected hk).prime _ ha
  have h₃ := (selected hl).prime _ hb
  have hh : u.1 ∣ v.1*v.2 := by rw [← he]; exact dvd_mul_right _ _
  rcases h₁.dvd_mul.mp hh with h|h
  · have hd := (Nat.prime_dvd_prime_iff_eq h₁ h₂).mp h
    rw [hd] at he
    exact Or.inl (Prod.ext hd (Nat.eq_of_mul_eq_mul_left h₂.pos he))
  · have hd := (Nat.prime_dvd_prime_iff_eq h₁ h₃).mp h
    rw [hd, mul_comm v.1] at he
    exact Or.inr (Prod.ext hd (Nat.eq_of_mul_eq_mul_left h₃.pos he))

lemma product_cost (hk : 256 ≤ k) (hl : 256 ≤ l) {S : Finset Links}
    (hs : S ⊆ labels k l) (a : ℕ) :
    (S.filter fun v => v.1*v.2 = a).card ≤ 2 := by
  let T := S.filter fun v => v.1*v.2 = a
  change T.card ≤ 2
  rcases T.eq_empty_or_nonempty with h|⟨u,hu⟩
  · simp [h]
  obtain ⟨hsu,hau⟩ := mem_filter.mp hu
  have he : T ⊆ {u,(u.2,u.1)} := by
    intro v hv
    obtain ⟨hsv,hav⟩ := mem_filter.mp hv
    simpa only [mem_insert, mem_singleton] using
      swapped hk hl (hs hsv) (hs hsu) (hav.trans hau.symm)
  exact (card_le_card he).trans ((card_insert_le _ _).trans (by simp))

lemma mates_bounds (hk : 256 ≤ k) (hl : 256 ≤ l) (hu : u ∈ labels k l)
    (hv : v ∈ mates k l u) :
    u.1*u.2 ≤ v.1*v.2 + width k l ∧ v.1*v.2 ≤ u.1*u.2 + width k l := by
  obtain ⟨hp,hq⟩ := mem_product.mp hu
  obtain ⟨hm,ha⟩ := mem_filter.mp hv
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  have h₁ := selected hk
  have h₂ := selected hl
  have ht := (h₁.common _ hp _ hr).1
  have hx := (h₂.common _ hq _ hs).1
  exact ⟨product_close ha (h₁.prime _ hp).pos (h₂.prime _ hq).pos
    (h₁.prime _ hr).pos (h₂.prime _ hs).pos (h₁.size _ hp) (h₂.size _ hq) ht hx,
    product_close ha.symm (h₁.prime _ hr).pos (h₂.prime _ hs).pos
    (h₁.prime _ hp).pos (h₂.prime _ hq).pos (h₁.size _ hr) (h₂.size _ hs) ht.symm hx.symm⟩

lemma width_pos (hk : 256 ≤ k) (hl : 256 ≤ l) (h : (candidates k l).Nonempty) :
    0 < width k l := by
  obtain ⟨⟨u,v,w⟩,ht⟩ := h
  obtain ⟨hu,hv,hw,hd⟩ := candidate_iff.mp ht
  by_contra! hz
  have he (p : Links) (hp : p ∈ mates k l u) : p.2 = u.2 ∨ p.2 = u.1 := by
    have := mates_bounds hk hl hu hp
    have hx : p.1*p.2 = u.1*u.2 := by omega
    rcases swapped hk hl (mem_filter.mp hp).1 hu hx with rfl|rfl <;> simp
  have := he v hv
  have := he w hw
  change u.2 ≠ v.2 ∧ u.2 ≠ w.2 ∧ v.2 ≠ w.2 at hd
  omega

lemma mates_card (hk : 256 ≤ k) (hl : 256 ≤ l) (hp : 0 < width k l)
    (hu : u ∈ labels k l) : (mates k l u).card ≤ 6*width k l := by
  let t := u.1*u.2
  have he (v) (hv : v ∈ mates k l u) : v.1*v.2 ∈ Icc (t-width k l) (t+width k l) := by
    have := mates_bounds hk hl hu hv
    rw [mem_Icc]
    unfold t
    omega
  apply le_trans (card_le_mul_card_image_of_maps_to he 2
    (fun a _ => product_cost hk hl (filter_subset _ _) a))
  rw [Nat.card_Icc]
  omega

theorem candidate_card (hk : 256 ≤ k) (hl : 256 ≤ l)
    (hp : 0 < width k l) :
    (candidates k l).card * res l ^ 2 ≤ 256 * (roof k * roof l)^3 := by
  have hm : (candidates k l).card ≤ (roof k*roof l)*(6*width k l)^2 := by
    apply (card_filter_le _ _).trans
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _u ∈ labels k l, (6*width k l)^2 := by
        apply sum_le_sum
        intro u hu
        rw [card_product,card_singleton,one_mul,card_product,← sq]
        exact Nat.pow_le_pow_left (mates_card hk hl hp hu) 2
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul,labels,card_product]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (shell_size hk) (shell_size hl))
  refine le_trans (Nat.mul_le_mul_right _ hm) ?_
  have hw : width k l * res l ≤ 2*roof k*roof l := Nat.div_mul_le_self _ _
  calc
    _ = (roof k*roof l)*36*(width k l*res l)^2 := by ring
    _ ≤ (roof k*roof l)*36*(2*roof k*roof l)^2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hw _)
    _ = 144*(roof k * roof l)^3 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by norm_num)

end Erdos749.Shear
