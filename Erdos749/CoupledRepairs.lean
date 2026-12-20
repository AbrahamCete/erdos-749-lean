import Erdos749.CoupledPoint
import Erdos749.CoupledBins

open Finset Real Erdos749.Tagged Erdos749.Tagged.Scheme
open scoped Classical
noncomputable section
namespace Erdos749.Coupled.Plan

/-! The auxiliary charge list is independent of every primary
assignment. The zero-tag lift reuses the full-pool raw interval lemma. -/

variable (P : Plan) {k l N : ℕ} {u v : ℕ × ℕ}

def labels (k l : ℕ) := P.bins k ×ˢ P.bins l
def alternatives (k l : ℕ) (u : ℕ × ℕ) :=
  (P.labels k l).filter fun v => P.u.aligned l u.1 u.2 v.1 v.2 ∧ u.2 ≠ v.2

def rawPair (k l : ℕ) (u : ℕ × ℕ) : P.u.Link k l := ((u.1,0),(u.2,0))

lemma raw_mem (hu : u ∈ P.labels k l) : P.rawPair k l u ∈ P.u.links k l :=
  P.u.mem_links.mpr ⟨P.bins_sub k (mem_product.mp hu).1,P.bins_sub l (mem_product.mp hu).2⟩

lemma raw_low (ha : P.u.aligned l u.1 u.2 v.1 v.2) :
    P.u.Low (P.rawPair k l u) (P.rawPair k l v) := by
  intro i hi
  simp [rawPair,Scheme.z,Scheme.bit,ha i hi]

lemma aux_distinct (hl : l < k) (hu : u ∈ P.labels k l) (hv : v ∈ P.alternatives k l u) :
    P.u.Active k l := by
  by_contra hn
  obtain ⟨hv,ha,hd⟩ := mem_filter.mp hv
  rcases P.u.inactive_pair hn (P.raw_mem hu) (P.raw_mem hv) (P.raw_low ha) with h|h
  · exact hd (congrArg (fun x : ℕ × ℕ => x.2) h)
  · have he : u.1 = v.2 := congrArg (fun x : ℕ × ℕ => x.1) h
    exact P.separate hl (mem_product.mp hu).1 (he.symm ▸ (mem_product.mp hv).2)

lemma alternatives_card (h : P.u.Active k l) (hu : u ∈ P.labels k l) :
    (P.alternatives k l u).card ≤ 6*P.u.width k l := by
  apply le_trans _ (P.u.raw_card h (P.raw_mem hu))
  apply card_le_card
  intro b hb
  obtain ⟨hm,ha,_⟩ := mem_filter.mp hb
  exact mem_image.mpr ⟨P.rawPair k l b,mem_filter.mpr ⟨P.raw_mem hm,P.raw_low ha⟩,rfl⟩

def trouble (w : P.s.Table) (k l : ℕ) (u v : ℕ × ℕ) :=
  ∀ i ∈ Ico l k, P.s.Y w i (P.plain k u.1) = P.s.Y w i (P.plain k v.1)

def bad (w : P.s.Table) (k l : ℕ) (u : ℕ × ℕ) :=
  (P.alternatives k l u).filter (P.trouble w k l u)
def repairs (w : P.s.Table) (k l : ℕ) :=
  (P.labels k l).biUnion fun u => (P.bad w k l u).image fun _ => u.1
def damaged (w : P.s.Table) (k : ℕ) :=
  ((range k).filter (P.u.Active k)).biUnion fun l => P.repairs w k l
def clean (w : P.s.Table) (k : ℕ) := P.bins k \ P.damaged w k

lemma clean_sub (w : P.s.Table) (k) : P.clean w k ⊆ P.u.shell k :=
  sdiff_subset.trans (P.bins_sub k)

lemma damage {w : P.s.Table} (hl : l < k) (hu : u ∈ P.labels k l)
    (hv : v ∈ P.alternatives k l u) (he : P.trouble w k l u v) : u.1 ∈ P.damaged w k := by
  have ha := P.aux_distinct hl hu hv
  exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨mem_range.mpr hl,ha⟩,
    mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨v,mem_filter.mpr ⟨hv,he⟩,rfl⟩⟩⟩

lemma labels_size (k l) : (P.labels k l).card ≤ P.u.P k*P.u.P l := by
  rw [labels,card_product]
  exact Nat.mul_le_mul ((card_le_card (P.bins_sub k)).trans (P.u.shell_size k))
    ((card_le_card (P.bins_sub l)).trans (P.u.shell_size l))

lemma aux_witness (hl : l < k) (hu : u ∈ P.labels k l) (hv : v ∈ P.alternatives k l u) :
    ∃ i < l, (P.s.z (P.plain k u.1) i : P.s.K) ≠ P.s.z (P.plain k v.1) i := by
  obtain ⟨hv,ha,hd⟩ := mem_filter.mp hv
  by_contra! h
  apply hd
  refine P.u.shell_inj (P.bins_sub l (mem_product.mp hu).2) (P.bins_sub l (mem_product.mp hv).2) ?_
  intro i hi
  have he : P.s.z (P.plain k u.1) i = P.s.z (P.plain k v.1) i := by
    simpa only [ZMod.val_natCast_of_lt (P.s.z_p (P.plain k u.1) i),
      ZMod.val_natCast_of_lt (P.s.z_p (P.plain k v.1) i)] using congrArg ZMod.val (h i hi)
  have he' := (P.s.z_split he).2
  unfold plain at he'
  rw [P.bit_point _ _ _ _ _ (hi.trans hl),P.bit_point _ _ _ _ _ (hi.trans hl)] at he'
  have := ha i hi
  omega

end Erdos749.Coupled.Plan
