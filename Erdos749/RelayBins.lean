import Erdos749.RelayFrames

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Relay

/-! A clock may be frozen for many consecutive physical shells.
Disjoint slices of one virtual alphabet prevent a hidden swap of the
two primes even when the virtual times are identical. -/

namespace Frames
variable (a : Frames) {k l t u : ℕ}

def lines (t : ℕ) (ht : a.clock.start ≤ t) :
    (Fin (2^t) × Fin (2^(a.rate*t))) ↪ ↥(a.clock.bins t) := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe,
    a.clock.bins_size ht,Clock.supply,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change t+(a.e-3)*t ≤ (a.e-2)*t
  have he := Nat.mul_le_mul_right t a.e_large
  rw [Nat.sub_mul,Nat.sub_mul]
  omega

def slice (t k : ℕ) : Finset ℕ :=
  if ht : a.clock.start ≤ t then
    if hk : k < 2^t then
      univ.image fun i : Fin (2^(a.rate*t)) => (a.lines t ht (⟨k,hk⟩,i)).val
    else ∅
  else ∅

lemma slice_mem {p : ℕ} (hp : p ∈ a.slice t k) : p ∈ a.clock.bins t := by
  unfold slice at hp
  split_ifs at hp with ht hk
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hp
    exact (a.lines t ht (⟨k,hk⟩,i)).property
  all_goals simp at hp

lemma unique_time {p : ℕ} (hk : p ∈ a.slice t k) (hl : p ∈ a.slice u l) : k = l := by
  have he : t = u := by
    rcases lt_trichotomy t u with h|h|h
    · exact (a.clock.separate h (a.slice_mem hl) (a.slice_mem hk)).elim
    · exact h
    · exact (a.clock.separate h (a.slice_mem hk) (a.slice_mem hl)).elim
  subst u
  unfold slice at hk hl
  split_ifs at hk hl with ht hk' hl' <;> try simp_all
  obtain ⟨i,hi⟩ := hk
  obtain ⟨j,hj⟩ := hl
  have hh := (a.lines t ht).injective (Subtype.ext (hi.trans hj.symm))
  exact congrArg Fin.val (congrArg Prod.fst hh)

lemma slice_card (ht : a.clock.start ≤ t) (hk : k < 2^t) :
    (a.slice t k).card = 2^(a.rate*t) := by
  simp only [slice,dite_eq_left ht,dite_eq_left hk]
  rw [card_image_of_injOn _,card_univ,Fintype.card_fin]
  intro i _ j _ he
  exact congrArg Prod.snd ((a.lines t ht).injective (Subtype.ext he))

abbrev Label := Fin a.m → ℕ
def stock (k : ℕ) (i : Fin a.m) := a.slice (a.cycles k i) k
def cell (s : a.Region) (k : ℕ) (i : Fin a.m) :=
  if i ∈ s then a.stock k i else {0}
def labels (s : a.Region) (k : ℕ) : Finset a.Label := Fintype.piFinset (a.cell s k)
def cut (s : a.Region) (x : a.Label) : a.Label := fun i => if i ∈ s then x i else 0

variable {x y : a.Label} {s : a.Region}

lemma valid : x ∈ a.labels s k ↔ ∀ i, x i ∈ a.cell s k i := Fintype.mem_piFinset
lemma inside (hx : x ∈ a.labels s k) {i} (hi : i ∈ s) :
    x i ∈ a.clock.s.shell (a.cycles k i) := by
  have := a.valid.mp hx i
  simp only [cell,hi,↓reduceIte] at this
  exact a.clock.bins_sub _ (a.slice_mem this)

lemma outside (hx : x ∈ a.labels s k) {i} (hi : i ∉ s) : x i = 0 := by
  simpa [cell,hi] using a.valid.mp hx i

lemma cut_in (hx : x ∈ a.labels univ k) (s : a.Region) : a.cut s x ∈ a.labels s k := by
  apply a.valid.mpr
  intro i
  have := a.valid.mp hx i
  by_cases hi : i ∈ s <;> simp_all [cell,cut]

lemma cover (s : a.Region) (x : a.Label) : a.cut s x + a.cut sᶜ x = x := by
  funext i
  by_cases hi : i ∈ s <;> simp [cut,hi]

lemma labels_size (hk : a.start ≤ k) (s : a.Region) :
    (a.labels s k).card = 2^(a.size s k) := by
  rw [labels,Fintype.card_piFinset,size,Frames.weight,mul_sum,← prod_pow_eq_pow_sum]
  have hi (i : Fin a.m) :
      (a.cell s k i).card = if i ∈ s then 2^(a.rate * a.load (a.time k) i) else 1 := by
    have hu := a.cycles_ready hk i
    by_cases h : i ∈ s
    · simp only [cell,h,↓reduceIte,stock,a.slice_card hu.1 hu.2]
      rfl
    · simp [cell,h]
  simp only [hi, ← prod_filter,filter_mem_eq_inter,univ_inter]

lemma size_all (k : ℕ) : a.size univ k = a.rate * a.time k := by
  rw [size,Frames.weight,a.total]

lemma partition (s : a.Region) (k : ℕ) :
    a.size s k + a.size sᶜ k = a.rate*a.time k := by
  rw [size,size,← mul_add,a.sum_eq]

end Frames

end Erdos749.Relay
