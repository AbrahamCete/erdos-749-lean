import Erdos749.PrismShift

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Prism

variable {p R n B x y z : ℕ} [Fact p.Prime] {m : ZMod p}

abbrev Triple (α : Type) := α × α × α
abbrev Cell (p : ℕ) := Point p × Triple ℕ

def cast3 (B : ℕ) (x y z : ℕ) := x + B*(y + B*z)
def read3 (B n : ℕ) : Triple ℕ := (n,n/B,n/B/B)
def area (B : ℕ) := B*(B*B)

def paint (R : ℕ) (m : ZMod p) (a : Cell p) :=
  cast3 (R*p) (glue R a.1.1 a.2.1) (glue R a.1.2 a.2.2.1) (glue R (form m a.1) a.2.2.2)

def cells (p : ℕ) [Fact p.Prime] (F : Finset ℕ) : Finset (Cell p) := univ ×ˢ F ×ˢ F ×ˢ F

def panel (R : ℕ) (m : ZMod p) (F : Finset ℕ) := (cells p F).image (paint R m)

lemma paint_lt {a : Cell p} (h : a ∈ cells p (range R)) (m : ZMod p) :
    paint R m a < area (R*p) := by
  simp only [cells,mem_product,mem_range] at h
  exact small (glue_lt _ h.2.1) (small (glue_lt _ h.2.2.1) (glue_lt _ h.2.2.2))

lemma paint_inj (R : ℕ) (m : ZMod p) : Set.InjOn (paint R m) ↑(cells p (range R)) := by
  rintro ⟨⟨a,b⟩,x,y,z⟩ h₁ ⟨⟨c,d⟩,i,j,k⟩ h₂ h
  simp only [mem_coe,cells,mem_product,mem_range] at h₁ h₂
  unfold paint cast3 at h
  dsimp only at h
  obtain ⟨hu,hv⟩ := pair_inj (glue_lt a h₁.2.1) (glue_lt c h₂.2.1) h
  obtain ⟨hw,hz⟩ := pair_inj (glue_lt b h₁.2.2.1) (glue_lt d h₂.2.2.1) hv
  obtain ⟨rfl,rfl⟩ := glue_inj h₁.2.1 h₂.2.1 hu
  obtain ⟨rfl,rfl⟩ := glue_inj h₁.2.2.1 h₂.2.2.1 hw
  obtain ⟨rfl,_⟩ := glue_inj h₁.2.2.2 h₂.2.2.2 hz
  rfl

lemma panel_sub {F G : Finset ℕ} (h : F ⊆ G) (R : ℕ) (m : ZMod p) :
    panel R m F ⊆ panel R m G :=
  image_mono _ (product_subset_product (subset_refl _)
    (product_subset_product h (product_subset_product h h)))

lemma panel_range (R : ℕ) (m : ZMod p) :
    panel R m (range R) ⊆ range (area (R*p)) := by
  intro i hi
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
  exact mem_range.mpr (paint_lt ha m)

lemma panel_card {F : Finset ℕ} (h : F ⊆ range R) (m : ZMod p) :
    (panel R m F).card = p^2*F.card^3 := by
  have hh : cells p F ⊆ cells p (range R) :=
    product_subset_product (subset_refl _) (product_subset_product h (product_subset_product h h))
  rw [panel,card_image_of_injOn ((paint_inj _ _).mono hh)]
  simp [cells,Point,ZMod.card]
  ring

def score (p R : ℕ) (t : Triple ℕ) (d : Triple Bool) : Point p :=
  (coarse p R t.1 d.1,coarse p R t.2.1 d.2.1)
def valid (R : ℕ) (m : ZMod p) (t : Triple ℕ) (d : Triple Bool) :=
  patch m (score p R t d) (coarse p R t.2.2 d.2.2)
def tray (R : ℕ) (t : Triple ℕ) (d : Triple Bool) :=
  choices R t.1 d.1 ×ˢ choices R t.2.1 d.2.1 ×ˢ choices R t.2.2 d.2.2
def fits (R : ℕ) (m : ZMod p) (t : Triple ℕ) (d : Triple Bool) :=
  valid R m t d ×ˢ tray R t d

lemma trays (hR : 0 < R) (t : Triple ℕ) :
    ∑ d, (tray R t d).card = (R+1)^3 := by
  simp only [tray,card_product,Fintype.sum_prod_type,← Finset.mul_sum,shifts hR,← Finset.sum_mul]
  ring

lemma capture {a b : Cell p} (ha : a ∈ cells p (range R)) (hb : b ∈ cells p (range R))
    (h : Near (area (R*p)) n (paint R m a) (paint R m b)) :
    ∃ d, a ∈ fits R m (read3 (R*p) n) d := by
  simp only [cells,mem_product,mem_range] at ha hb
  unfold paint cast3 at h
  obtain ⟨hh,h'⟩ := split (glue_lt _ ha.2.1) (glue_lt _ hb.2.1) h
  obtain ⟨hj,hk⟩ := split (glue_lt _ ha.2.2.1) (glue_lt _ hb.2.2.1) h'
  obtain ⟨i,hi,he⟩ := shift ha.2.1 hb.2.1 hh
  obtain ⟨j,hj,hf⟩ := shift ha.2.2.1 hb.2.2.1 hj
  obtain ⟨k,hk,hg⟩ := shift ha.2.2.2 hb.2.2.2 hk
  let d : Triple Bool := (i,j,k)
  let t := read3 (R*p) n
  have hu : score p R t d = a.1 + b.1 := Prod.ext he.symm hf.symm
  have hv : a.1 ∈ valid R m t d := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [hu,add_sub_cancel_left]
    exact hg
  exact ⟨d,mem_product.mpr ⟨hv,mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hk⟩⟩⟩⟩

lemma panel_upper (R : ℕ) (m : ZMod p) (n : ℕ) :
    (wide (area (R*p)) (panel R m (range R)) n).card ≤
    ∑ d, (valid R m (read3 (R*p) n) d).card * (tray R (read3 (R*p) n) d).card := by
  let t := read3 (R*p) n
  have hs : wide (area (R*p)) (panel R m (range R)) n ⊆
      (univ.biUnion (fits R m t)).image (paint R m) := by
    intro x hx
    obtain ⟨hx,y,hy,he⟩ := mem_filter.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    obtain ⟨d,hd⟩ := capture ha hb he
    exact mem_image.mpr ⟨a,mem_biUnion.mpr ⟨d,mem_univ _,hd⟩,rfl⟩
  refine (card_le_card hs).trans (card_image_le.trans (card_biUnion_le.trans ?_))
  exact sum_le_sum fun d _ => (card_product _ _).le

end Erdos749.Moment.Prism
