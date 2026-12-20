import Erdos749.HorizonFrame

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Horizon

open Mosaic Quint Localize Sextet
variable {X Y S T D P Q I U Z : V} {i j q m n k N R H L s t a₁ a₂ a₃ : ℕ}
  {a : Coin} {K δ σ c b : ℝ} {C G : Finset V}

/-- If all six old non-anchor points are far below a frame, no large
reflection can use their union. The exceptional close pair of the frame
would have to receive two old mates and also the first new mate. -/
lemma separated (h : Arc i q s Y) (hx : X.card ≤ 6)
    (hz : ∀ j ∈ X, i+q < j ∧ j < s) : ¬ Witness X Y S n := by
  intro hw
  obtain ⟨x,y,z,u,v,w,h⟩ := h
  have hh : S \ X ⊆ Y := fun _ hj =>
    (mem_union.mp (hw.inside (mem_sdiff.mp hj).1)).resolve_left (mem_sdiff.mp hj).2
  have hy := h.count
  have hp := hw.big
  have hm := card_sdiff_add_card_inter S X
  have hcnt := card_le_card (inter_subset_right (s₁ := S) (s₂ := X))
  have hs : 4*s ≤ n := by
    obtain ⟨j,hj⟩ := card_pos.mp (show 0 < (S \ X).card by omega)
    exact (h.zone (hh hj)).1.trans (hw.sym _ (mem_sdiff.mp hj).1).1
  have he (j) (hj : j ∈ S ∩ X) : n-j ∈ Y := by
    have hu := hz _ (mem_inter.mp hj).2
    exact (mem_union.mp (hw.inside (hw.sym _ (mem_inter.mp hj).1).2)).resolve_left
      (fun hv => by have := hz _ hv;omega)
  have ht := hw.size hy.le
  have htop (j) (hj : j ∈ S ∩ X) : n-j ∈ ({v,w} : V) := by
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp ht
    obtain ⟨k,hk,hkj⟩ : ∃ k ∈ S ∩ X, k ≠ j := by
      by_cases haj : a = j
      · exact ⟨b,hb,by omega⟩
      exact ⟨a,ha,haj⟩
    have hj' := hz _ (mem_inter.mp hj).2
    have hk' := hz _ (mem_inter.mp hk).2
    exact mem_insert.mpr ((h.near (he j hj) (he k hk)
      (by omega) (by omega) (by omega)).imp_right mem_singleton.mpr)
  have small : (S ∩ X).card ≤ 2 := by
    refine le_trans (card_le_card_of_injOn (s := S ∩ X) (t := {v,w}) (fun j => n-j)
      (fun j hj => htop j hj) ?_) ((card_insert_le _ _).trans (by simp))
    intro j hj k hk heq
    have := (hw.sym _ (mem_inter.mp hj).1).1
    have := (hw.sym _ (mem_inter.mp hk).1).1
    change n-j=n-k at heq
    omega
  have hys : Y ⊆ S := by
    have hq : S \ X = Y := eq_of_subset_of_card_le hh (by omega)
    exact hq ▸ sdiff_subset
  have hl := h.left
  have hq := h.scale
  have hl' : i+q < n-w := by
    have hw' : w ∈ S := hys (by rw [h.pts];simp)
    rcases mem_union.mp (hw.inside (hw.sym w hw').2) with g | g
    · exact (hz _ g).1
    have := h.zone g
    omega
  have hxx : x ∈ S := hys (by rw [h.pts];simp)
  have hu : n-x ∈ ({v,w} : V) := by
    have hh := h.link
    have hh' : n-x ∈ Y := (mem_union.mp (hw.inside (hw.sym _ hxx).2)).resolve_left
      (fun e => by have := hz _ e;have := h.far;omega)
    simp only [h.pts,mem_insert,mem_singleton] at hh' ⊢
    have := h.lo; have := h.mid; have := h.up; have := h.far
    omega
  obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp ht
  have h1 := htop a ha
  have h2 := htop b hb
  have := hz _ (mem_inter.mp ha).2
  have := hz _ (mem_inter.mp hb).2
  have := (hw.sym _ hxx).1
  have := h.lo
  simp only [mem_insert,mem_singleton] at h1 h2 hu
  omega

lemma orthogonal (a : Coin) (hr : 12 ≤ R) (hx : X ∈ six N) (hy : Y ∈ six N)
    (h : Arc i q s Y) (hz : ∀ j ∈ X, i+q < j ∧ j < s) :
    matrix a R (range N) X Y = 0 := by
  by_contra ht
  have hm := reflected_row hr (subset_refl _) hx hy ht
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < Y.card by rw [h.size];decide)
  have hu : j ∉ X := fun e => by have := hz _ e; have := h.zone hj; omega
  obtain ⟨S,n,_,hw⟩ := hm _ (mem_sdiff.mpr ⟨hj,hu⟩)
  exact separated h (small_iff.mp hx).2 hz hw

end Erdos749.Moment.Horizon
