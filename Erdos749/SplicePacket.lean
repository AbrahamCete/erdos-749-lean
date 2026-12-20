import Erdos749.SpliceBank

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Splice
open Trellis Harbor

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

variable {D : Lane n}

abbrev Bands (D : Lane n) := Bool → Finset (Word D.gap)
abbrev Cells (D : Lane n) (k : ℕ) := Tags k → Finset (Word D.width)

structure Packet (D : Lane n) (k : ℕ) where
  core : Cells D k
  φ : Phase (Word n) k

namespace Packet

variable (P : Packet D k) (S : Bands D)

def raw : Family (Word n) k := fun i => D.deck (P.core i) (S i.1)
def layer : Family (Word n) k := paint (P.raw S) P.φ
def store : Finset (Word n) := gather (P.layer S)

def slip (i : Tags k) (p : Ports) := D.front (P.φ i).val + D.offset p

def tickets : Finset (Tags k × Word D.width) :=
  univ.filter (fun t => ∃ p, t.2 - P.slip t.1 p ∈ P.core t.1)

def query (W : Finset (Word D.width)) (t : Word D.width) :=
  P.tickets.filter fun z => t-z.2 ∈ W

lemma raw_size {r s : ℕ} (h : ∀ i, (P.core i).card = r) (hs : ∀ i, (S i).card = s)
    (i : Tags k) : (P.raw S i).card = r*s := by rw [raw, D.deck_size, h,hs]

lemma store_size {r s : ℕ} (h : ∀ i, (P.core i).card = r) (hs : ∀ i, (S i).card = s) :
    (P.store S).card ≤ 2*k*(r*s) :=
  gather_size fun i => slide_card.trans (P.raw_size S h hs i)

lemma store_mem {x : Word n} : x ∈ P.store S ↔ ∃ i, x ∈ P.layer S i := by
  simp [store, gather]

lemma layer_mem {x : Word n} {i : Tags k} :
    x ∈ P.layer S i ↔ x - P.φ i ∈ P.raw S i := mem_slide

lemma ticket {i : Tags k} (h : (x:Word n) ∈ P.layer S i) :
    (i,D.front x) ∈ P.tickets := by
  have hh := D.mem_deck.mp ((P.layer_mem S).mp h)
  let r := (x:Word n) - P.φ i
  have he : (r.val : Word n) + (P.φ i).val = (x:Word n) := by simp [r]
  obtain ⟨p,hp⟩ := D.front_sum he
  refine mem_filter.mpr ⟨mem_univ _,p,?_⟩
  have hc : D.front x - P.slip i p = D.front r.val := by
    rw [slip, sub_add_eq_sub_sub_swap, ← hp, add_sub_cancel_right]
  exact hc.symm ▸ hh.1

lemma middle {i : Tags k} (h : (x:Word n) ∈ P.layer S i) :
    ∃ e : Fin 2, D.body x - D.body (P.φ i).val - (e.val:Word D.gap) ∈ S i.1 := by
  have hh := D.mem_deck.mp ((P.layer_mem S).mp h)
  let r := (x:Word n) - P.φ i
  have he : (r.val : Word n) + (P.φ i).val = (x:Word n) := by simp [r]
  obtain ⟨p,hp⟩ := D.body_sum he
  refine ⟨p,?_⟩
  rw [sub_right_comm, ← hp, add_sub_cancel_right]
  exact hh.2

end Packet


namespace Packet

variable (P : Packet D k) (S : Bands D)

lemma piece {i : Tags k} (h : (x:Word n) ∈ P.layer S i)
    (hb : b ≤ D.b) {W : Finset (Word (b-a))}
    (hk : ∀ y, D.body y ∈ S i.1 → cut a b y ∈ W) :
    ∃ e : Fin 2, cut a b x - cut a b (P.φ i).val - (e.val:Word (b-a)) ∈ W := by
  let r := (x:Word n) - P.φ i
  have he : (r.val : Word n) + (P.φ i).val = (x:Word n) := by simp [r]
  obtain ⟨p,hp,hh⟩ := cut_sum (hb.trans D.right) he a
  refine ⟨⟨p,hp⟩,?_⟩
  rw [← hh]
  dsimp only
  rw [add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_right]
  exact hk _ (D.mem_deck.mp ((P.layer_mem S).mp h)).2

lemma bounded (hc : ∀ i j, Bound (P.core i) (P.core j) r)
    (hs : ∀ i j, Bound (S i) (S j) s) :
    Bound (P.store S) (P.store S) (2*k*(2*k*(8*r*s))) :=
  mixed_self _ (paint_cap (fun _ _ => D.deck_bound (hc _ _) (hs _ _)) _)

lemma opp (hc : ∀ i j, Bound (P.core i) (P.core j) r)
    (hs : Bound (S false) (S true) 1) : Opposite (P.raw S) (8*r) := by
  intro i
  rw [← Nat.mul_one (8*r)]
  exact D.deck_bound (hc (Harbor.a i) (Harbor.b i)) hs

end Packet

end Erdos749.Splice
