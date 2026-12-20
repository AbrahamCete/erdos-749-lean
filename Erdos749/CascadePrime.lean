import Erdos749.CascadeClock

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

namespace Clock
variable (c : Clock) {k l : ℕ} {x y : Link}

def blank (k : ℕ) : c.s.Word k := fun _ => ⟨0,c.s.T_pos⟩
def plain (k l a b : ℕ) : c.s.Link k l := ((a,c.blank k),(b,c.blank l))
def pair (k l a b : ℕ) : Link := (c.digit k a,c.digit l b)

lemma pair_mem (hx : x ∈ c.words k ×ˢ c.words l) :
    ∃ a ∈ c.bins k, ∃ b ∈ c.bins l, x = c.pair k l a b := by
  obtain ⟨hx,hy⟩ := mem_product.mp hx
  obtain ⟨a,ha,he⟩ := mem_image.mp hx
  obtain ⟨b,hb,hf⟩ := mem_image.mp hy
  exact ⟨a,ha,b,hb,Prod.ext he.symm hf.symm⟩

lemma plain_mem {a b : ℕ} (ha : a ∈ c.bins k) (hb : b ∈ c.bins l) :
    c.plain k l a b ∈ c.s.links k l :=
  c.s.mem_links.mpr ⟨c.bins_sub _ ha,c.bins_sub _ hb⟩

lemma plain_low {a b u v : ℕ} (hl : l ≤ k)
    (he : Aligned l (c.pair k l a b) (c.pair k l u v)) :
    c.s.Low (c.plain k l a b) (c.plain k l u v) := by
  intro i hi
  have hk := hi.trans_le hl
  simpa [Tagged.Scheme.z,Tagged.Scheme.bit,pair,digit,plain,blank,hi,hk] using he i hi

lemma pinned (hl : l < k) (hi : ¬c.Active k l)
    (hx : x ∈ c.words k ×ˢ c.words l) (hy : y ∈ c.words k ×ˢ c.words l)
    (he : Aligned l x y) : x = y := by
  obtain ⟨a,ha,b,hb,rfl⟩ := c.pair_mem hx
  obtain ⟨u,hu,v,hv,rfl⟩ := c.pair_mem hy
  rcases c.s.inactive_pair hi (c.plain_mem ha hb) (c.plain_mem hu hv)
      (c.plain_low hl.le he) with h|h
  · have eq : (a,b) = (u,v) := h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    rfl
  · have eq : (a,b) = (v,u) := h
    exact (c.separate hl ha ((Prod.mk.inj eq).1.symm ▸ hv)).elim

lemma diagonal (hk : 2 ≤ k) (hx : x ∈ c.words k ×ˢ c.words k)
    (hy : y ∈ c.words k ×ˢ c.words k) (he : Aligned k x y) : x = y ∨ x = y.swap := by
  obtain ⟨a,ha,b,hb,rfl⟩ := c.pair_mem hx
  obtain ⟨u,hu,v,hv,rfl⟩ := c.pair_mem hy
  rcases c.s.inactive_pair (c.s.diagonal hk) (c.plain_mem ha hb) (c.plain_mem hu hv)
      (c.plain_low le_rfl he) with h|h
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,b) = (u,v) from h)
    exact Or.inl rfl
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (a,b) = (v,u) from h)
    exact Or.inr rfl

lemma near (hl : l ≤ k) (hk : k < 2*l)
    (hx : x ∈ c.words k ×ˢ c.words l) (hy : y ∈ c.words k ×ˢ c.words l)
    (he : Aligned l x y) (hh : x.2 = y.2) : x.1 = y.1 := by
  obtain ⟨a,ha,b,_,rfl⟩ := c.pair_mem hx
  obtain ⟨u,hu,v,_,rfl⟩ := c.pair_mem hy
  have hh' : c.s.P k < c.s.D^l := by
    rw [Tagged.Scheme.P,c.s.D_power]
    apply Nat.pow_lt_pow_right (by decide)
    change c.e*k < c.h*l
    nlinarith [c.room,c.many]
  have hs := c.s.selected k
  have ha := c.bins_sub _ ha
  have hu := c.bins_sub _ hu
  suffices a = u by rw [this]; rfl
  apply c.s.digits_inj (hs.prime _ ha).pos (hs.prime _ hu).pos
    ((hs.size _ ha).trans_lt hh') ((hs.size _ hu).trans_lt hh') (hs.common _ ha _ hu)
  intro i hi
  have eq := he i hi
  rw [hh] at eq
  simpa [pair,digit,hi.trans_le hl] using Nat.add_right_cancel eq

lemma count (hl : l ≤ k) (hi : c.Active k l) (hx : x ∈ c.words k ×ˢ c.words l) :
    ((c.words k ×ˢ c.words l).filter (Aligned l x)).card ≤ 6*c.s.width k l := by
  obtain ⟨a,ha,b,hb,rfl⟩ := c.pair_mem hx
  let T := (c.s.mates (c.plain k l a b)).image c.s.raw
  let f := fun t : ℕ × ℕ => c.pair k l t.1 t.2
  refine le_trans (card_le_card (t := T.image f) ?_) (card_image_le.trans
    (c.s.raw_card hi (c.plain_mem ha hb)))
  intro z hz
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  obtain ⟨u,hu,v,hv,rfl⟩ := c.pair_mem hz
  exact mem_image.mpr ⟨(u,v),mem_image.mpr ⟨c.plain k l u v,mem_filter.mpr
    ⟨c.plain_mem hu hv,c.plain_low hl he⟩,rfl⟩,rfl⟩

end Clock

end Erdos749.Cascade
