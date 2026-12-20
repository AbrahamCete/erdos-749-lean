import Erdos749.CascadeDeck

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

namespace Level

variable (d : Level) {k l N : ℕ} {u v : Word} {x y : Link}
    {X : Book} {τ σ : Deal}

def key (k : ℕ) (u : Word) : Key := (k,d.lead u)

def tail (τ : Deal) (k : ℕ) (u : Word) := d.tag u - τ (d.key k u)

def Kept (X : Book) (τ : Deal) (k : ℕ) (u : Word) :=
  d.tail τ k u ∈ X k ∧ d.tag u = τ (d.key k u) + d.tail τ k u

def batch (X : Book) (τ : Deal) (k : ℕ) := (d.pool k).filter (d.Kept X τ k)

def Ret (X : Book) (τ : Deal) (k l : ℕ) (x : Link) :=
  d.Kept X τ k x.1 ∧ d.Kept X τ l x.2

def tails (τ : Deal) (k l : ℕ) (x : Link) := (d.tail τ k x.1,d.tail τ l x.2)

lemma batch_sub (X : Book) (τ : Deal) (k) : d.batch X τ k ⊆ d.pool k :=
  filter_subset _ _

lemma pairs_info :
    x ∈ pairs (d.batch X τ) k l ↔ x ∈ d.links k l ∧ d.Ret X τ k l x := by
  simp only [pairs,batch,links,mem_product,mem_filter,Ret]
  tauto

lemma tails_mem (h : d.Ret X τ k l x) : d.tails τ k l x ∈ pairs X k l :=
  mem_product.mpr ⟨h.1.1,h.2.1⟩

lemma tail_key (hu : d.Kept X τ k u) (hv : d.Kept X σ k u) (he : d.tail τ k u = d.tail σ k u) :
    τ (d.key k u) = σ (d.key k u) := by
  have hh := hu.2.symm.trans hv.2
  rw [he] at hh
  exact add_right_cancel hh

lemma tail_inj (hu : u ∈ d.batch X τ k) (hv : v ∈ d.batch X τ k)
    (hh : d.lead u = d.lead v) (he : d.tail τ k u = d.tail τ k v) : u = v := by
  obtain ⟨hu,hu'⟩ := mem_filter.mp hu
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  have he' : d.tag u = d.tag v := by rw [hu'.2,hv'.2,he,key,key,hh]
  calc
    _ = _ := (d.pool_info hu).2.2
    _ = _ := by rw [hh,he']
    _ = _ := (d.pool_info hv).2.2.symm

def emit (τ : Deal) (k : ℕ) (x : Link) := join d.A x.1 (τ (k,x.1) + x.2)

lemma emitted (ha : x.1 ∈ d.c.words k) (τ : Deal) :
    d.lead (d.emit τ k x) = x.1 ∧ d.tail τ k (d.emit τ k x) = x.2 := by
  have hs : Short k d.A x.1 := d.c.small k _ ha
  have hh : d.lead (d.emit τ k x) = x.1 := top_join hs _
  refine ⟨hh,?_⟩
  rw [tail,key,hh,tag,emit,rest_join d.apos hs]
  funext i
  exact Nat.add_sub_cancel_left _ _

lemma packet (hτ : τ ∈ d.deck N) (hk : k ≤ N) (hs : Small k d.b (X k)) :
    d.batch X τ k = (d.c.words k ×ˢ X k).image (d.emit τ k) := by
  ext u
  constructor
  · intro hu
    obtain ⟨hu,hh⟩ := mem_filter.mp hu
    obtain ⟨ha,_,he⟩ := d.pool_info hu
    refine mem_image.mpr ⟨(d.lead u,d.tail τ k u),mem_product.mpr ⟨ha,hh.1⟩,?_⟩
    change join d.A (d.lead u) (τ (d.key k u) + d.tail τ k u) = u
    rw [← hh.2]
    exact he.symm
  · intro hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    have hh := (d.slot hτ hk ha).add (hs _ hb)
    have ht : τ (k,x.1) + x.2 ∈ box k (2*d.B) := by
      rw [two_mul,mem_box]
      exact hh
    refine mem_filter.mpr ⟨mem_image.mpr
      ⟨(x.1,τ (k,x.1) + x.2),mem_product.mpr ⟨ha,ht⟩,rfl⟩,?_⟩
    obtain ⟨he,hf⟩ := d.emitted ha τ
    exact ⟨hf.symm ▸ hb,by rw [key,he,hf,tag,emit,rest_join d.apos (d.c.small _ _ ha)]⟩

lemma batch_size (hτ : τ ∈ d.deck N) (hk : k ≤ N) (hs : Small k d.b (X k)) :
    (d.batch X τ k).card = (d.c.words k).card * (X k).card := by
  rw [d.packet hτ hk hs,card_image_of_injOn _,card_product]
  intro x hx y hy he
  obtain ⟨hu,hv⟩ := d.emitted (x := x) (mem_product.mp hx).1 τ
  obtain ⟨ha,hb⟩ := d.emitted (x := y) (mem_product.mp hy).1 τ
  rw [he] at hu hv
  exact Prod.ext (hu.symm.trans ha) (hv.symm.trans hb)

end Level

end Erdos749.Cascade
