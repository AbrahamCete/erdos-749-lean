import Erdos749.SplitWitness

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Split

abbrev Pair := ℕ × ℕ
variable {k l : ℕ} {s t : ℝ} {on : ℕ → Prop} {u v : Pair} (a : Rate s t)

def Rate.pairs (a : Rate s t) (k l : ℕ) := a.pool k ×ˢ a.pool l

def Rate.mates (a : Rate s t) (on : ℕ → Prop) (k l : ℕ) (u : Pair) :=
  (a.pairs k l).filter fun v => aligned on l u.1 u.2 v.1 v.2

lemma Rate.swapped (hk : start ≤ k) (hl : start ≤ l)
    (hu : u ∈ a.pairs k l) (hv : v ∈ a.pairs k l)
    (he : u.1*u.2 = v.1*v.2) : u = v ∨ u = v.swap := by
  obtain ⟨hp,hq⟩ := mem_product.mp hu
  obtain ⟨ha,hb⟩ := mem_product.mp hv
  have h₁ := (a.good hk).prime _ hp
  have h₂ := (a.good hk).prime _ ha
  have h₃ := (a.good hl).prime _ hb
  have hh : u.1 ∣ v.1*v.2 := by rw [← he]; exact dvd_mul_right _ _
  rcases h₁.dvd_mul.mp hh with h|h
  · have hd := (Nat.prime_dvd_prime_iff_eq h₁ h₂).mp h
    rw [hd] at he
    exact Or.inl (Prod.ext hd (Nat.eq_of_mul_eq_mul_left h₂.pos he))
  · have hd := (Nat.prime_dvd_prime_iff_eq h₁ h₃).mp h
    rw [hd, mul_comm v.1] at he
    exact Or.inr (Prod.ext hd (Nat.eq_of_mul_eq_mul_left h₃.pos he))

lemma Rate.product_cost (hk : start ≤ k) (hl : start ≤ l) {S : Finset Pair}
    (hs : S ⊆ a.pairs k l) (j : ℕ) :
    (S.filter fun v => v.1*v.2 = j).card ≤ 2 := by
  let T := S.filter fun v => v.1*v.2 = j
  change T.card ≤ 2
  rcases T.eq_empty_or_nonempty with h|⟨u,hu⟩
  · simp [h]
  obtain ⟨hsu,hau⟩ := mem_filter.mp hu
  have he : T ⊆ {u,u.swap} := by
    intro v hv
    obtain ⟨hsv,hav⟩ := mem_filter.mp hv
    simpa only [mem_insert, mem_singleton] using
      a.swapped hk hl (hs hsv) (hs hsu) (hav.trans hau.symm)
  exact (card_le_card he).trans ((card_insert_le _ _).trans (by simp))

lemma Rate.bounds (hk : start ≤ k) (hl : start ≤ l) (hu : u ∈ a.pairs k l)
    (hv : v ∈ a.mates on k l u) :
    u.1*u.2 ≤ v.1*v.2+width on t k l ∧ v.1*v.2 ≤ u.1*u.2+width on t k l := by
  obtain ⟨hp,hq⟩ := mem_product.mp hu
  obtain ⟨hm,ha⟩ := mem_filter.mp hv
  obtain ⟨hr,hs⟩ := mem_product.mp hm
  have h₁ := a.good hk
  have h₂ := a.good hl
  have ht := h₁.common _ hp _ hr
  have hx := h₂.common _ hq _ hs
  exact ⟨product_close ha (h₁.prime _ hp).pos (h₂.prime _ hq).pos
    (h₁.prime _ hr).pos (h₂.prime _ hs).pos (h₁.size _ hp).2 (h₂.size _ hq).2 ht hx,
    product_close (show aligned on l v.1 v.2 u.1 u.2 from fun i hi => (ha i hi).symm)
      (h₁.prime _ hr).pos (h₂.prime _ hs).pos (h₁.prime _ hp).pos (h₂.prime _ hq).pos
      (h₁.size _ hr).2 (h₂.size _ hs).2 ht.symm hx.symm⟩

lemma Rate.fixed (hk : start ≤ k) (hl : start ≤ l) (hu : u ∈ a.pairs k l)
    (hv : v ∈ a.mates on k l u) (ha : ¬Active on t k l) :
    v = u ∨ v = u.swap := by
  apply a.swapped hk hl (mem_filter.mp hv).1 hu
  have hh := a.bounds hk hl hu hv
  rw [active_iff] at ha
  omega

lemma Rate.single (hl : start ≤ l) (hkl : l < k) (hu : u ∈ a.pairs k l)
    (hv : v ∈ a.mates on k l u) (ha : ¬Active on t k l) : v = u := by
  rcases a.fixed (hl.trans hkl.le) hl hu hv ha with h|h
  · exact h
  · have he := a.disjoint hl hkl (mem_product.mp hu).1 (mem_product.mp (mem_filter.mp hv).1).2
    simp [h] at he

lemma Rate.count (hk : start ≤ k) (hl : start ≤ l) (hu : u ∈ a.pairs k l)
    (ha : Active on t k l) :
    (a.mates on k l u).card * res on l ≤ 2^(bits t k+bits t l+4) := by
  let m := u.1*u.2
  let d := width on t k l
  have he (v) (hv : v ∈ a.mates on k l u) : v.1*v.2 ∈ Icc (m-d) (m+d) := by
    have := a.bounds hk hl hu hv
    rw [mem_Icc]
    unfold m d
    omega
  have hh : (a.mates on k l u).card ≤ 6*d := by
    apply le_trans (card_le_mul_card_image_of_maps_to he 2
      (fun j _ => a.product_cost hk hl (filter_subset _ _) j))
    rw [Nat.card_Icc]
    have : 0 < d := active_iff.mp ha
    omega
  refine (Nat.mul_le_mul_right _ hh).trans ?_
  have hi : d * res on l ≤ 2*roof t k*roof t l := Nat.div_mul_le_self _ _
  rw [mul_assoc,pow_add,pow_add]
  unfold roof at hi
  linarith only [hi,Nat.zero_le (2^bits t k*2^bits t l)]

end Erdos749.Split
