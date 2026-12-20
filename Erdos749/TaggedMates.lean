import Erdos749.TaggedPool

open Finset Real
open scoped Classical
noncomputable section
namespace Erdos749.Tagged.Scheme

variable (s : Scheme) {k l : ℕ}

def raw (u : s.Link k l) : ℕ × ℕ := (u.1.1,u.2.1)
def mates (u : s.Link k l) := (s.links k l).filter (s.Low u)

lemma swapped {u v : ℕ × ℕ} (hu : u ∈ s.shell k ×ˢ s.shell l) (hv : v ∈ s.shell k ×ˢ s.shell l)
    (he : u.1*u.2 = v.1*v.2) : u = v ∨ u = (v.2,v.1) := by
  obtain ⟨hp,hq⟩ := mem_product.mp hu
  obtain ⟨ha,hb⟩ := mem_product.mp hv
  have h₁ := (s.selected k).prime _ hp
  have h₂ := (s.selected k).prime _ ha
  have h₃ := (s.selected l).prime _ hb
  have hh : u.1 ∣ v.1*v.2 := by rw [← he]; exact dvd_mul_right _ _
  rcases h₁.dvd_mul.mp hh with h|h
  · have hd := (Nat.prime_dvd_prime_iff_eq h₁ h₂).mp h
    rw [hd] at he
    exact Or.inl (Prod.ext hd (Nat.eq_of_mul_eq_mul_left h₂.pos he))
  · have hd := (Nat.prime_dvd_prime_iff_eq h₁ h₃).mp h
    rw [hd, mul_comm v.1] at he
    exact Or.inr (Prod.ext hd (Nat.eq_of_mul_eq_mul_left h₃.pos he))

lemma product_cost {S : Finset (ℕ × ℕ)}
    (hs : S ⊆ s.shell k ×ˢ s.shell l) (a : ℕ) :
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
      s.swapped (hs hsv) (hs hsu) (hav.trans hau.symm)
  exact (card_le_card he).trans ((card_insert_le _ _).trans (by simp))

variable {u v : s.Link k l}

lemma mate_bound (hu : u ∈ s.links k l) (hv : v ∈ s.links k l) (ha : s.Low u v) :
    u.1.1*u.2.1 ≤ v.1.1*v.2.1 + s.width k l := by
  obtain ⟨hp,hq⟩ := s.mem_links.mp hu
  obtain ⟨hr,hs⟩ := s.mem_links.mp hv
  have h₁ := s.selected k
  have h₂ := s.selected l
  exact s.product_close (s.align_low ha) (h₁.prime _ hp).pos (h₂.prime _ hq).pos
    (h₁.prime _ hr).pos (h₂.prime _ hs).pos (h₁.size _ hp) (h₂.size _ hq)
    (h₁.common _ hp _ hr) (h₂.common _ hq _ hs)

lemma inactive_pair (h : ¬s.Active k l) (hu : u ∈ s.links k l) (hv : v ∈ s.links k l)
    (ha : s.Low u v) : s.raw u = s.raw v ∨ s.raw u = ((s.raw v).2,(s.raw v).1) := by
  apply s.swapped (mem_product.mpr (s.mem_links.mp hu)) (mem_product.mpr (s.mem_links.mp hv))
  have := s.inactive_zero h
  have := s.mate_bound hu hv ha
  have := s.mate_bound hv hu (fun i hi => (ha i hi).symm)
  unfold raw
  dsimp
  omega

lemma raw_card (h : s.Active k l) (hu : u ∈ s.links k l) :
    ((s.mates u).image s.raw).card ≤ 6*s.width k l := by
  let t := u.1.1*u.2.1
  have hs : (s.mates u).image s.raw ⊆ s.shell k ×ˢ s.shell l := by
    intro w hw
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    exact mem_product.mpr (s.mem_links.mp (mem_filter.mp hv).1)
  have he (w) (hw : w ∈ (s.mates u).image s.raw) :
      w.1*w.2 ∈ Icc (t-s.width k l) (t+s.width k l) := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hw
    obtain ⟨hv,ha⟩ := mem_filter.mp hv
    have := s.mate_bound hu hv ha
    have := s.mate_bound hv hu (fun i hi => (ha i hi).symm)
    rw [mem_Icc]
    dsimp [t,raw]
    omega
  apply le_trans (card_le_mul_card_image_of_maps_to he 2 (fun a _ => s.product_cost hs a))
  rw [Nat.card_Icc]
  have := s.width_pos h
  omega

lemma mates_card (h : s.Active k l) (hu : u ∈ s.links k l) :
    (s.mates u).card ≤ 6*s.width k l * s.T^k := by
  let U := (s.mates u).image s.raw ×ˢ (univ : Finset (s.Word k))
  have hf : (s.mates u).card ≤ U.card := by
    apply card_le_card_of_injOn (fun v => (s.raw v,v.1.2))
    · exact fun v hv => mem_product.mpr ⟨mem_image_of_mem _ hv,mem_univ _⟩
    · intro v hv w hw he
      obtain ⟨hm,ht⟩ := Prod.mk.inj he
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hm
      have hh : v.1 = w.1 := Prod.ext h₁ ht
      apply Prod.ext hh
      apply Prod.ext h₂
      funext i
      apply Fin.ext
      have hv' := (s.low_split (mem_filter.mp hv).2 i i.isLt).2
      have hw' := (s.low_split (mem_filter.mp hw).2 i i.isLt).2
      rw [hh] at hv'
      simpa [bit] using Nat.add_left_cancel (hv'.symm.trans hw')
  unfold U at hf
  rw [card_product,card_univ,s.word_card] at hf
  exact hf.trans (Nat.mul_le_mul_right _ (s.raw_card h hu))

end Erdos749.Tagged.Scheme
