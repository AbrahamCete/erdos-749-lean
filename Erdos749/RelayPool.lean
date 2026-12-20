import Erdos749.RelayCount

open Finset Real AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

namespace Plan
variable (a : Plan) {k l p : ℕ} {u : Word} {x y : Link} {s : a.Region}

def slots (k : ℕ) := Cascade.box k (2^b)
def lead (u : Word) := top a.core.A u
def tag (u : Word) := rest a.core.A u
def heads (x : Link) : Link := (a.lead x.1,a.lead x.2)
def full (s : a.Region) (k : ℕ) :=
  (a.core.words s k ×ˢ slots k).image fun t => join a.core.A t.1 t.2
def pool (s : a.Region) (k l : ℕ) := a.full s k ×ˢ a.full s l

lemma slot_count (k : ℕ) : (slots k).card = 2^(b*k) := by
  rw [slots,box_card,pow_mul]

lemma info (hu : u ∈ a.full s k) :
    a.lead u ∈ a.core.words s k ∧ a.tag u ∈ slots k ∧ u = join a.core.A (a.lead u) (a.tag u) := by
  obtain ⟨⟨w,z⟩,h,rfl⟩ := mem_image.mp hu
  obtain ⟨hw,hz⟩ := mem_product.mp h
  have hh : Short k a.core.A w := a.core.small s k _ hw
  simp only [lead,tag,top_join hh,rest_join a.core.positive hh]
  exact ⟨hw,hz,trivial⟩

lemma fit (s : a.Region) (k) : Small k a.D (a.full s k) := by
  intro u hu
  obtain ⟨⟨w,z⟩,h,rfl⟩ := mem_image.mp hu
  obtain ⟨hw,hz⟩ := mem_product.mp h
  have hu : Short k a.core.A w := a.core.small s k _ hw
  have hv : Short k (2^b) z := Cascade.mem_box.mp hz
  refine ⟨fun i hi => ?_,fun i hi => ?_⟩
  · have h₁ := hu.1 _ hi
    have h₂ := Nat.mul_le_mul_left (2*a.core.A) (hv.1 _ hi)
    change join a.core.A w z i < 2^(a.h+b+1)
    rw [pow_succ,pow_add,join]
    change w i+2*a.core.A*z i < a.core.A*2^b*2
    rw [Nat.mul_succ] at h₂
    linarith
  · simp [join,hu.2 _ hi,hv.2 _ hi]

lemma bounded (hp : 2^a.D ≤ p) (s : a.Region) (k l) :
    Bounded p k l (a.pool s k l) := by
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_product.mp hx
  exact ⟨(a.fit s k x.1 h₁).mono hp,(a.fit s l x.2 h₂).mono hp⟩

lemma full_count (hk : a.start ≤ k) (s : a.Region) :
    (a.full s k).card ≤ 2^(a.size s k+b*k) := by
  apply card_image_le.trans
  rw [card_product,slot_count,a.core.words_size hk,pow_add]
  exact le_rfl

lemma pool_count (hk : a.start ≤ k) (hl : a.start ≤ l) (s : a.Region) :
    (a.pool s k l).card ≤ 2^(a.gross s k l) := by
  rw [pool,card_product,gross,pow_add]
  exact Nat.mul_le_mul (a.full_count hk s) (a.full_count hl s)

lemma head_mem (hx : x ∈ a.pool s k l) : a.heads x ∈ a.core.words s k ×ˢ a.core.words s l :=
  mem_product.mpr ⟨(a.info (mem_product.mp hx).1).1,(a.info (mem_product.mp hx).2).1⟩

lemma head_align (hl : l ≤ k) (hx : x ∈ a.pool s k l) (hy : y ∈ a.pool s k l)
    (he : Aligned l x y) : Aligned l (a.heads x) (a.heads y) := by
  intro i hi
  have H (z : Link) (hz : z ∈ a.pool s k l) :
      a.lead z.1 i + a.lead z.2 i = (z.1 i+z.2 i) % (2*a.core.A) := by
    obtain ⟨ha,hb⟩ := mem_product.mp (a.head_mem hz)
    have h₁ : a.lead z.1 i < a.core.A := (a.core.small s k _ ha).1 _ (hi.trans_le hl)
    have h₂ : a.lead z.2 i < a.core.A := (a.core.small s l _ hb).1 _ hi
    rw [Nat.add_mod]
    exact (Nat.mod_eq_of_lt (by omega : a.lead z.1 i + a.lead z.2 i < 2*a.core.A)).symm
  unfold heads
  dsimp only
  rw [H _ hx,H _ hy,he i hi]

lemma pool_mates (hl : l < k) (hx : x ∈ a.pool s k l) :
    ((a.pool s k l).filter (Aligned l x)).card ≤ 2^(a.rows k l) := by
  let T := (a.core.words s k ×ˢ a.core.words s l).filter (Aligned l (a.heads x))
  let f := fun y : Link => (a.heads y,a.tag y.1)
  have he : T.card ≤ 2^(a.e*(k-l)) := a.core.word_count hl (a.head_mem hx)
  refine le_trans (card_le_card_of_injOn (t := T ×ˢ slots k) f ?_ ?_) ?_
  · intro y hy
    obtain ⟨hy,h⟩ := mem_filter.mp hy
    exact mem_product.mpr ⟨mem_filter.mpr ⟨a.head_mem hy,a.head_align hl.le hx hy h⟩,
      (a.info (mem_product.mp hy).1).2.1⟩
  · intro y hy z hz h
    obtain ⟨hy,h₁⟩ := mem_filter.mp hy
    obtain ⟨hz,h₂⟩ := mem_filter.mp hz
    obtain ⟨hh,ht⟩ := Prod.mk.inj h
    have hu : a.lead y.1 = a.lead z.1 := congrArg Prod.fst hh
    have ha : y.1 = z.1 := calc
      _ = _ := (a.info (mem_product.mp hy).1).2.2
      _ = _ := by rw [hu,ht]
      _ = _ := (a.info (mem_product.mp hz).1).2.2.symm
    exact Prod.ext ha (aligned_right (a.fit s l _ (mem_product.mp hy).2)
      (a.fit s l _ (mem_product.mp hz).2) (h₁.symm.trans h₂) (fun i _ => congrFun ha i))
  · rw [card_product,slot_count,rows,pow_add]
    exact Nat.mul_le_mul_right _ he

end Plan

end Erdos749.Relay
