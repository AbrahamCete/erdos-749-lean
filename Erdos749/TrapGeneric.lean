import Mathlib.Topology.Baire.LocallyCompactRegular
import Erdos749.FiniteLimit
import Erdos749.TrapQuant

open Finset Filter AdditiveCombinatorics Erdos749.Packets
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap

open Topology

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

/-!
A prefix extension lemma for the compact space of capped binary
sequences. The conclusion is relative to that space, never to the
entire Cantor space or to the space of putative bases.
-/

def decode (x : ℕ → Bool) := {i | x i = true}

def legal (c : ℕ) := {x : ℕ → Bool | ∀ n : ℕ, sumRep (decode x) n ≤ c}

abbrev Space (c : ℕ) := ↥(legal c)

def sequence (x : Space c) := decode x.val

lemma agrees (x : ℕ → Bool) (T : Finset ℕ) :
    ∀ᶠ y in 𝓝 x, ∀ i ∈ T, y i = x i := by
  apply T.eventually_all.mpr
  intro i _
  exact ((continuous_apply i).tendsto x).eventually
    (by simp [nhds_discrete] : ∀ᶠ v in 𝓝 (x i), v = x i)

theorem legal_closed (c : ℕ) : IsClosed (legal c) := by
  rw [isClosed_iff_frequently]
  intro x hx n
  obtain ⟨y,hy,he⟩ := (hx.and_eventually (agrees x (range (n+1)))).exists
  have hh : ∀ i ≤ n, i ∈ box (decode y) (n+1) ↔ i ∈ decode x := by
    intro i hi
    have hu := he i (mem_range.mpr (by omega))
    simp [mem_box,decode,hu,show i < n+1 by omega]
  rw [← (FiniteTest.signals hh).1,(FiniteTest.clipped (decode y) (Nat.lt_succ_self n)).1]
  exact hy n

instance (c : ℕ) : CompactSpace (Space c) :=
  isCompact_iff_compactSpace.mp (legal_closed c).isCompact

lemma fragment (x : Space c) (N : ℕ) (n : ℕ) :
    ways (box (sequence x) N) (box (sequence x) N) n ≤ c := by
  have hh : compatible (sequence x) (sequence x) c :=
    fun m => (self _ _).le.trans (x.property m)
  have he : (box (sequence x) N : Set ℕ) ⊆ sequence x := fun _ h => (mem_box.mp h).2
  exact (hh.mono he he).finite n

def binary (F : Finset ℕ) (i : ℕ) := decide (i ∈ F)

@[simp] lemma decode_binary (F : Finset ℕ) : decode (binary F) = F := by
  ext
  simp [decode,binary]

def point (hc : ∀ n, ways F F n ≤ c) : Space c :=
  ⟨binary F,fun n => by rw [decode_binary,← self]; exact finite_compatible hc n⟩

@[simp] lemma sequence_point (hc : ∀ n, ways F F n ≤ c) : sequence (point hc) = F :=
  decode_binary F

instance (c : ℕ) : Nonempty (Space c) :=
  ⟨point (F := ∅) (by simp [ways,solutions])⟩

def realizations (c : ℕ) (P : Finset ℕ → Prop) : Set (Space c) :=
  {x | ∃ F : Finset ℕ, P F ∧ (F : Set ℕ) ⊆ sequence x}

lemma realizations_open (c : ℕ) (P : Finset ℕ → Prop) : IsOpen (realizations c P) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨F,hF,hx⟩
  have hh := (continuous_subtype_val.tendsto x).eventually (agrees x.val F)
  refine mem_of_superset hh ?_
  intro y hy
  refine ⟨F,hF,?_⟩
  intro i hi
  exact (hy i hi).trans (hx hi)

def extendible (c : ℕ) (P : Finset ℕ → Prop) :=
  ∀ (N : ℕ) (F : Finset ℕ), F ⊆ range N → (∀ n, ways F F n ≤ c) →
    ∃ G : Finset ℕ, G ∩ range N = F ∧ (∀ n, ways G G n ≤ c) ∧ P G

lemma realizations_dense {P : Finset ℕ → Prop} (hp : extendible c P) :
    Dense (realizations c P) := by
  intro x
  have hh (N : ℕ) := hp N _ (box_range _ _) (fragment x N)
  choose G hf hc hg using hh
  let y (N : ℕ) := point (hc N)
  have ht : Tendsto y atTop (𝓝 x) := by
    rw [tendsto_subtype_rng,tendsto_pi_nhds]
    intro i
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_gt_atTop i] with N hn
    change decide (i ∈ G N) = x.val i
    have hh := Finset.ext_iff.mp (hf N) i
    simp [mem_box,hn,sequence,decode] at hh
    simp [hh]
  refine mem_closure_of_tendsto ht (Eventually.of_forall fun N => ?_)
  exact ⟨_,hg N,by simp [y]⟩

theorem generic {P : ℕ → Finset ℕ → Prop}
    (hp : ∀ j, extendible c (P j)) :
    ∀ᶠ x in _root_.residual (Space c), ∀ j, ∃ F : Finset ℕ, P j F ∧ (F : Set ℕ) ⊆ sequence x := by
  apply eventually_countable_forall.mpr
  intro j
  exact residual_of_dense_open (realizations_open _ _) (realizations_dense (hp j))

end Erdos749.Trap
