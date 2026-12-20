import Erdos749.SextetCone

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Horizon

open Mosaic Quint Localize Sextet
variable {X Y S T D P Q I U Z : V} {i j q m n k N R H L s t a₁ a₂ a₃ : ℕ}
  {a : Coin} {K δ σ c b : ℝ} {C G : Finset V}

/-- Two small anchors and a six-set that completes them to four strict pairs.
The only close pair among the six is the top pair. -/
structure Frame (i q s : ℕ) (Y : V) (x y z u v w : ℕ) : Prop where
  left : i < q
  scale : q ≤ s
  pts : Y = {x,y,z,u,v,w}
  lo : 4*s ≤ x ∧ x < 5*s
  mid : 10*s ≤ y ∧ y < 11*s
  up : 29*s ≤ z ∧ z < 32*s
  far : 35*s ≤ u ∧ u < 38*s
  top : 39*s ≤ v ∧ v < w ∧ w < 41*s
  link : x+u = i+w ∧ y+z = i+w ∧ i+q+v = i+w

def anchor (i q : ℕ) : V := {i,i+q}
def Arc (i q s : ℕ) (Y : V) := ∃ x y z u v w, Frame i q s Y x y z u v w

lemma anchor_two (hq : 0 < q) (i) : (anchor i q).card = 2 := card_pair (by omega)

variable {x y z u v w : ℕ}

lemma Frame.count (h : Frame i q s Y x y z u v w) : Y.card = 6 := by
  obtain ⟨hl,hs,rfl,h1,h2,h3,h4,h5,_⟩ := h
  have ha : x ∉ ({y,z,u,v,w} : V) := by simp; omega
  have hb : y ∉ ({z,u,v,w} : V) := by simp; omega
  have hc : z ∉ ({u,v,w} : V) := by simp; omega
  have hd : u ∉ ({v,w} : V) := by simp; omega
  rw [card_insert_of_notMem ha,card_insert_of_notMem hb,card_insert_of_notMem hc,
    card_insert_of_notMem hd,card_pair (by omega)]

lemma Frame.zone (h : Frame i q s Y x y z u v w) (hj : j ∈ Y) :
    4*s ≤ j ∧ j < 41*s := by
  obtain ⟨hl,hs,rfl,h1,h2,h3,h4,h5,_⟩ := h
  simp only [mem_insert,mem_singleton] at hj
  omega

lemma Frame.near (h : Frame i q s Y x y z u v w) (hj : j ∈ Y) (hk : k ∈ Y)
    (hne : j ≠ k) (ha : j < k+s) (hb : k < j+s) : j = v ∨ j = w := by
  obtain ⟨hl,hs,rfl,h1,h2,h3,h4,h5,_⟩ := h
  simp only [mem_insert,mem_singleton] at hj hk
  omega

lemma Frame.disjoint (h : Frame i q s Y x y z u v w) : Disjoint (anchor i q) Y := by
  refine disjoint_left.mpr fun j hj hy => ?_
  have h1 := h.zone hy
  have h2 := h.scale
  have h3 := h.left
  simp only [anchor,mem_insert,mem_singleton] at hj
  omega

lemma Frame.balanced (h : Frame i q s Y x y z u v w) :
    Octa.Balanced (anchor i q ∪ Y) := by
  refine Quint.balanced_iff.mpr ⟨?_,i+w,?_⟩
  · rw [card_union_of_disjoint h.disjoint,h.count,anchor_two (by have := h.left;omega)]
  intro j hj
  have he := h.link
  simp only [anchor,h.pts,mem_union,mem_insert,mem_singleton] at hj ⊢
  omega

lemma Frame.recognize {x' y' z' u' v' w'}
    (h : Frame i q s Y x y z u v w) (hh : Frame i q s Y x' y' z' u' v' w') :
    x = x' ∧ y = y' ∧ w = w' := by
  obtain ⟨hl,hs,rfl,h1,h2,h3,h4,h5,_⟩ := h
  have hX : x' ∈ ({x,y,z,u,v,w} : V) := by rw [hh.pts];simp
  have hY : y' ∈ ({x,y,z,u,v,w} : V) := by rw [hh.pts];simp
  have hW : w' ∈ ({x,y,z,u,v,w} : V) := by rw [hh.pts];simp
  have hW' : w ∈ ({x',y',z',u',v',w'} : V) := by rw [← hh.pts];simp
  simp only [mem_insert,mem_singleton] at hX hY hW hW'
  have := hh.lo; have := hh.mid; have := hh.top; have := hh.up; have := hh.far
  omega

lemma Arc.zone (h : Arc i q s Y) (hj : j ∈ Y) : 4*s ≤ j ∧ j < 41*s := by
  obtain ⟨_,_,_,_,_,_,he⟩ := h
  exact he.zone hj

lemma Arc.size (h : Arc i q s Y) : Y.card = 6 := by
  obtain ⟨_,_,_,_,_,_,he⟩ := h
  exact he.count

lemma Arc.endpoints (h : Arc i q s Y) :
    Disjoint (anchor i q) Y ∧ Octa.Balanced (anchor i q ∪ Y) := by
  obtain ⟨_,_,_,_,_,_,he⟩ := h
  exact ⟨he.disjoint,he.balanced⟩

end Erdos749.Moment.Horizon
