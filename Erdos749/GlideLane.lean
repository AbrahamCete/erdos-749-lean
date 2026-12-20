import Erdos749.GlideFare

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Glide

/-- Coordinate projection onto one physical clock. -/
def take (i : Bool) (x : Word) : Word := fun t => if lamp t = i then x t else 0
def cut (i : Bool) (x : Link) : Link := (take i x.1, take i x.2)
def join (z : Word × Word) : Word := fun t => if lamp t then z.1 t else z.2 t

lemma recover (x : Word) : join (take true x, take false x) = x := by
  funext t
  cases h : lamp t <;> simp [join, take, h]

lemma link_inj : Function.Injective (fun x : Link => (cut true x, cut false x)) := by
  intro x y he
  have h := Prod.mk.inj he
  have a := Prod.mk.inj h.1
  have b := Prod.mk.inj h.2
  exact Prod.ext (by rw [← recover x.1, a.1, b.1, recover])
    (by rw [← recover x.2, a.2, b.2, recover])

lemma cutting {l : ℕ} {x y : Link} (h : Aligned l x y) (i : Bool) :
    Aligned l (cut i x) (cut i y) := by
  intro j hj
  simp only [cut, take]
  split <;> [exact h _ hj; rfl]

def rack (S : Bool → Finset Word) := (S true ×ˢ S false).image join

def Pure (S : Bool → Finset Word) := ∀ i, ∀ u ∈ S i, take i u = u

lemma take_join {S : Bool → Finset Word} (h : Pure S) {u : Word × Word}
    (hu : u ∈ S true ×ˢ S false) :
    take true (join u) = u.1 ∧ take false (join u) = u.2 := by
  obtain ⟨a,b⟩ := mem_product.mp hu
  constructor
  · have g : take true (join u) = take true u.1 := by
      funext t; cases f : lamp t <;> simp [take, join, f]
    exact g.trans (h _ _ a)
  · have g : take false (join u) = take false u.2 := by
      funext t; cases f : lamp t <;> simp [take, join, f]
    exact g.trans (h _ _ b)

lemma rack_size {S : Bool → Finset Word} (h : Pure S) :
    (rack S).card = (S true).card * (S false).card := by
  unfold rack
  rw [card_image_of_injOn _, card_product]
  intro u hu v hv e
  have a := take_join h hu
  have b := take_join h hv
  rw [e] at a
  exact Prod.ext (a.1.symm.trans b.1) (a.2.symm.trans b.2)

lemma rack_iff {S : Bool → Finset Word} (h : Pure S) {u : Word} :
    u ∈ rack S ↔ ∀ i, take i u ∈ S i := by
  constructor
  · intro hu i
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨a,b⟩ := take_join h hv
    cases i
    · rw [b]; exact (mem_product.mp hv).2
    · rw [a]; exact (mem_product.mp hv).1
  · exact fun g => mem_image.mpr ⟨_, mem_product.mpr ⟨g true, g false⟩, recover u⟩

namespace Plan
variable (a : Plan) {i : Bool} {k l p : ℕ}

/-- Only the disjoint bin slices from Relay are needed here. -/
def frame : Relay.Frames where
  m := 1
  load := fun t _ => t
  lamp := fun _ => 0
  mono := fun h _ => h
  total := fun t => by simp
  at_row := fun {t i j} h => ⟨j,h,Subsingleton.elim _ _,rfl⟩
  time := id
  early := fun _ => le_rfl
  ordered := id
  pace := fun _ => le_rfl
  e := a.e
  e_large := a.big
  start := a.clock.start
  ready := fun h _ => ⟨h, Nat.lt_two_pow_self⟩

def primes (i : Bool) (k : ℕ) := a.frame.slice (a.v i k) k

lemma primes_in (hp : p ∈ a.primes i k) : p ∈ a.clock.s.shell (a.v i k) :=
  a.clock.bins_sub _ (a.frame.slice_mem hp)

def emit (i : Bool) (k p : ℕ) : Word := fun t =>
  if t < k ∧ lamp t = i then a.clock.s.x (load i t) p else 0

def lane (k : ℕ) (i : Bool) := (a.primes i k).image (a.emit i k)
def full (k : ℕ) := rack (a.lane k)

lemma pure (k) : Pure (a.lane k) := by
  intro i u hu
  obtain ⟨p,_,rfl⟩ := mem_image.mp hu
  funext t; by_cases h : lamp t = i <;> simp [take,emit,h]

lemma member {u : Word} (hu : u ∈ a.full k) (i : Bool) : take i u ∈ a.lane k i :=
  (rack_iff (a.pure k)).mp hu i

lemma emits (k p : ℕ) (i : Bool) : Short k (2^a.D) (a.emit i k p) := by
  constructor
  · intro t ht
    unfold emit
    split
    · exact a.clock.s.x_lt _ _
    · positivity
  · intro t ht
    simp [emit,not_lt.mpr ht]

lemma small {u : Word} (hu : u ∈ a.full k) : Short k (2^a.D) u := by
  have h (t) : ∃ v, Short k (2^a.D) v ∧ v t = u t := by
    obtain ⟨p,_,hp⟩ := mem_image.mp (a.member hu (lamp t))
    exact ⟨_, a.emits k p (lamp t), by simp [hp, take]⟩
  constructor
  · intro j hj; obtain ⟨v,hv,e⟩ := h j; rw [← e]; exact hv.1 _ hj
  · intro j hj; obtain ⟨v,hv,e⟩ := h j; rw [← e]; exact hv.2 _ hj

lemma lane_size (i : Bool) (hk : a.J ≤ k) :
    (a.lane k i).card = 2^((a.e-3)*a.v i k) := by
  have d := a.ready i hk
  unfold lane
  rw [card_image_of_injOn _]
  · exact a.frame.slice_card d.1 d.2
  intro p hp q hq he
  apply a.clock.s.shell_inj (a.primes_in hp) (a.primes_in hq)
  intro j hj
  obtain ⟨t,ht,hl,hr⟩ := at_row (hj.trans_le (a.fits i hk))
  simpa [emit,ht,hl,hr] using congrFun he t

lemma supply (hk : a.J ≤ k) :
    (a.full k).card = 2^((a.e-3)*(a.v true k + a.v false k)) := by
  rw [full,rack_size (a.pure k),a.lane_size _ hk,a.lane_size _ hk,← pow_add,mul_add]

end Plan

end Erdos749.Glide
