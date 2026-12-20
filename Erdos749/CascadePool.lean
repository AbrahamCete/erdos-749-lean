import Erdos749.CascadePrime

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! A full pool is used only to count possible collisions, not as the
chosen alphabet. Each leading prime may temporarily have every tag. -/

structure Level where
  c : Clock
  b : ℕ
  r : ℕ

def exposure (k l : ℕ) := if k < 2*l then k+l else k

namespace Level
variable (d : Level) {k l : ℕ} {u : Word} {x y : Link}

def R := d.c.e+d.r
def H := d.c.h+d.b+2
def A := d.c.radix
def B := 2^d.b
def tag (u : Word) := rest d.A u
def lead (u : Word) := top d.A u
def names (x : Link) : Link := (d.lead x.1,d.lead x.2)

lemma apos : 0 < d.A := by unfold A Clock.radix; positivity
lemma bpos : 0 < d.B := by unfold B; positivity

def pool (k : ℕ) :=
  (d.c.words k ×ˢ box k (2*d.B)).image (fun x => join d.A x.1 x.2)

def links (k l : ℕ) := d.pool k ×ˢ d.pool l

lemma pool_info (hu : u ∈ d.pool k) :
    d.lead u ∈ d.c.words k ∧ d.tag u ∈ box k (2*d.B) ∧ u = join d.A (d.lead u) (d.tag u) := by
  obtain ⟨⟨a,t⟩,h,rfl⟩ := mem_image.mp hu
  obtain ⟨ha,ht⟩ := mem_product.mp h
  have hh : Short k d.A a := d.c.small k _ ha
  simp only [lead,tag,top_join hh,rest_join d.apos hh]
  exact ⟨ha,ht,trivial⟩

lemma small (k) : Small k d.H (d.pool k) := by
  intro v hv
  obtain ⟨⟨a,t⟩,h,rfl⟩ := mem_image.mp hv
  obtain ⟨ha,ht⟩ := mem_product.mp h
  exact join_short (d.c.small k a ha) (mem_box.mp ht)

lemma pool_card (k) : (d.pool k).card ≤ 2^((d.c.e+d.b+1)*k) := by
  apply card_image_le.trans
  rw [card_product,box_card]
  apply (Nat.mul_le_mul_right _ (d.c.upper k)).trans
  rw [B,mul_pow,← pow_mul,← pow_add,← pow_add]
  exact le_of_eq (by congr 1; ring)

lemma labels (hx : x ∈ d.links k l) : d.names x ∈ d.c.words k ×ˢ d.c.words l :=
  mem_product.mpr ⟨(d.pool_info (mem_product.mp hx).1).1,
    (d.pool_info (mem_product.mp hx).2).1⟩

lemma aligned (hl : l ≤ k) (hx : x ∈ d.links k l) (hy : y ∈ d.links k l)
    (he : Aligned l x y) : Aligned l (d.names x) (d.names y) := by
  intro i hi
  have H (z : Link) (hz : z ∈ d.links k l) :
      d.lead z.1 i + d.lead z.2 i = (z.1 i+z.2 i) % (2*d.A) := by
    obtain ⟨ha,hb⟩ := mem_product.mp (d.labels hz)
    have h₁ : d.lead z.1 i < d.A := (d.c.small k _ ha).1 _ (hi.trans_le hl)
    have h₂ : d.lead z.2 i < d.A := (d.c.small l _ hb).1 _ hi
    rw [Nat.add_mod]
    exact (Nat.mod_eq_of_lt (by omega : d.lead z.1 i + d.lead z.2 i < 2*d.A)).symm
  unfold names
  dsimp only
  rw [H _ hx,H _ hy,he i hi]

lemma lead_eq (hl : l ≤ k) (hx : x ∈ d.links k l) (hy : y ∈ d.links k l)
    (he : Aligned l x y) (ht : d.lead x.1 = d.lead y.1) : d.names x = d.names y :=
  Prod.ext ht (aligned_right (d.c.small l _ (mem_product.mp (d.labels hx)).2)
    (d.c.small l _ (mem_product.mp (d.labels hy)).2) (d.aligned hl hx hy he)
    (fun i _ => congrFun ht i))

lemma pool_count (hl : l ≤ k) (hi : d.c.Active k l) (hx : x ∈ d.links k l) :
    ((d.links k l).filter (Aligned l x)).card ≤ 6*d.c.s.width k l*(2*d.B)^k := by
  let T := (d.c.words k ×ˢ d.c.words l).filter (Aligned l (d.names x))
  let f := fun y : Link => (d.names y,d.tag y.1)
  have he : T.card ≤ 6*d.c.s.width k l := d.c.count hl hi (d.labels hx)
  refine le_trans (card_le_card_of_injOn (t := T ×ˢ box k (2*d.B)) f ?_ ?_) ?_
  · intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    exact mem_product.mpr ⟨mem_filter.mpr ⟨d.labels hy,d.aligned hl hx hy h⟩,
      (d.pool_info (mem_product.mp hy).1).2.1⟩
  · intro y hy z hz h
    obtain ⟨hy,h₁⟩ := mem_filter.mp hy
    obtain ⟨hz,h₂⟩ := mem_filter.mp hz
    obtain ⟨hh,ht⟩ := Prod.mk.inj h
    have hu : d.lead y.1 = d.lead z.1 := congrArg Prod.fst hh
    have ha : y.1 = z.1 := calc
      _ = _ := (d.pool_info (mem_product.mp hy).1).2.2
      _ = _ := by rw [hu,ht]
      _ = _ := (d.pool_info (mem_product.mp hz).1).2.2.symm
    exact Prod.ext ha (aligned_right (d.small l _ (mem_product.mp hy).2)
      (d.small l _ (mem_product.mp hz).2) (h₁.symm.trans h₂) (fun i _ => congrFun ha i))
  · rw [card_product,box_card]
    exact Nat.mul_le_mul_right _ he

end Level

end Erdos749.Cascade
