import Erdos749.PulseKit

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Pulse

/-! The shorter word can be replaced by a single canonical copy on
all the clocks which did not change. The long word remains untouched;
it will be thinned in the full alphabet, not in this projection. -/

namespace Kit
variable (a : Kit) {p k l : ℕ} {R : Row p} {u v : Word} {x y : Link}

abbrev labels (l : ℕ) := a.code.labels univ l

def read (l : ℕ) (u : Word) : a.code.Label :=
  if h : u ∈ a.full l then (mem_image.mp h).choose else 0

def base (l : ℕ) : a.code.Label :=
  if h : (a.labels l).Nonempty then h.choose else 0

lemma decode (hu : u ∈ a.full l) :
    a.read l u ∈ a.labels l ∧ a.code.raw l (a.read l u) = u := by
  rw [read,dite_eq_left hu]
  exact (mem_image.mp hu).choose_spec

lemma stock (hu : u ∈ a.full l) (i) :
    a.read l u i ∈ a.code.stock l i := by
  simpa only [Relay.Frames.cell,mem_univ,↓reduceIte] using a.code.valid.mp (a.decode hu).1 i

def patch (k l : ℕ) (y : a.code.Label) : a.code.Label :=
  fun i => if i ∈ a.region k l then y i else a.base l i

def rebase (k l : ℕ) (u : Word) := a.code.raw l (a.patch k l (a.read l u))
def lowered (k l : ℕ) := (a.full l).image (a.rebase k l)
def pool (k l : ℕ) := a.full k ×ˢ a.lowered k l
def replace (k l : ℕ) (x : Link) : Link := (x.1,a.rebase k l x.2)
def whole (k l : ℕ) := a.full k ×ˢ a.full l

lemma lower_sub (k l) : a.lowered k l ⊆ a.full l := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
  have hh := (a.decode hv).1
  have ht : (a.labels l).Nonempty := ⟨_,hh⟩
  have hb : a.base l ∈ a.labels l := by rw [base,dite_eq_left ht]; exact ht.choose_spec
  apply mem_image.mpr
  refine ⟨a.patch k l (a.read l v),a.code.valid.mpr fun i => ?_,rfl⟩
  unfold patch
  split_ifs
  · exact a.code.valid.mp hh i
  · exact a.code.valid.mp hb i

lemma lower_count (hl : a.start ≤ l) (k) : (a.lowered k l).card ≤ 2^(a.bill k l) := by
  let s := a.region k l
  let f (z : a.code.Label) := a.code.raw l (a.patch k l z)
  have hc : a.lowered k l ⊆ (a.code.labels s l).image f := by
    intro w hw
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hw
    refine mem_image.mpr ⟨_,a.code.cut_in (a.decode hu).1 s,?_⟩
    apply congrArg (a.code.raw l)
    funext i
    by_cases h : i ∈ s <;> simp [patch,Relay.Frames.cut,s] at h ⊢ <;> simp [h]
  exact (card_le_card hc).trans (card_image_le.trans (a.code.labels_size hl s).le)

lemma sub (k l) : a.pool k l ⊆ a.whole k l :=
  product_subset_product (fun _ h => h) (a.lower_sub k l)

lemma in_pool (hx : x ∈ a.whole k l) : a.replace k l x ∈ a.pool k l :=
  mem_product.mpr ⟨(mem_product.mp hx).1,mem_image_of_mem _ (mem_product.mp hx).2⟩

lemma fixed (hs : a.start ≤ l) (hl : l < k) (hx : x ∈ a.whole k l) (hy : y ∈ a.whole k l)
    (he : Aligned l x y) {i : Fin a.m} (hi : i ∉ a.region k l) :
    a.read l x.2 i = a.read l y.2 i := by
  obtain ⟨hu,hv⟩ := mem_product.mp hx
  obtain ⟨hw,hz⟩ := mem_product.mp hy
  have hg : a.code.cycles k i ≤ a.code.load l i := a.frozen hs hl hi
  have ha := a.code.split_align hl.le (a.decode hu).1 (a.decode hv).1
    (a.decode hw).1 (a.decode hz).1 (by simpa only [(a.decode hu).2,(a.decode hv).2,
      (a.decode hw).2,(a.decode hz).2,Prod.mk.eta] using he) (mem_univ i)
  rcases a.code.lock hg (a.decode hu).1 (a.decode hv).1
    (a.decode hw).1 (a.decode hz).1 ha (mem_univ i) with h|h
  · exact congrArg Prod.snd h
  · have hs : a.read l x.2 i = a.read k y.1 i := congrArg Prod.snd h
    have hc := a.stock hv i
    rw [hs] at hc
    exact (hl.ne (a.code.unique_time hc (a.stock hw i))).elim

lemma replace_same (hs : a.start ≤ l) (hl : l < k) (hx : x ∈ a.whole k l) (hy : y ∈ a.whole k l)
    (he : Same R k l x y) : Same R k l (a.replace k l x) (a.replace k l y) := by
  refine ⟨fun j hj => ?_,he.2⟩
  have eq := he.1 _ hj
  have hu := congrFun (a.decode (mem_product.mp hx).2).2 j
  have hv := congrFun (a.decode (mem_product.mp hy).2).2 j
  change x.1 j + a.rebase k l x.2 j = y.1 j + a.rebase k l y.2 j
  by_cases hi : a.code.lamp j ∈ a.region k l
  · have hi' : a.code.lamp j ∈ a.region k l := hi
    simp only [rebase,Relay.Frames.raw,patch,hi',↓reduceIte] at hu hv ⊢
    omega
  · have hi' : a.code.lamp j ∉ a.region k l := hi
    simp only [rebase,Relay.Frames.raw,patch,hi',↓reduceIte,a.fixed hs hl hx hy he.1 hi'] at hu hv ⊢
    omega

lemma vertical (hx : x ∈ a.whole k l) (hy : y ∈ a.whole k l)
    (he : Same R k l x y) (hh : x.1 = y.1) : x = y := by
  exact Prod.ext hh (aligned_right (a.code.small univ l _ (mem_product.mp hx).2)
    (a.code.small univ l _ (mem_product.mp hy).2) he.1 (fun i _ => congrFun hh i))

def col (k : ℕ) (x : Link) (i : Fin a.m) := (a.read k x.1 i,a.read k x.2 i)

lemma col_inj (k : ℕ) : Set.InjOn (a.col k) ↑(a.whole k k) := by
  intro x hx y hy he
  obtain ⟨hu,hv⟩ := mem_product.mp hx
  obtain ⟨hw,hz⟩ := mem_product.mp hy
  have h₁ : a.read k x.1 = a.read k y.1 := funext fun i => congrArg Prod.fst (congrFun he i)
  have h₂ : a.read k x.2 = a.read k y.2 := funext fun i => congrArg Prod.snd (congrFun he i)
  exact Prod.ext ((a.decode hu).2.symm.trans ((congrArg _ h₁).trans (a.decode hw).2))
    ((a.decode hv).2.symm.trans ((congrArg _ h₂).trans (a.decode hz).2))

lemma diagonal (hx : x ∈ a.whole k k) :
    (fibre R k k (a.whole k k) x).card ≤ 2^a.m := by
  let T (i : Fin a.m) : Finset (ℕ × ℕ) := {a.col k x i,(a.col k x i).swap}
  apply le_trans (b := (Fintype.piFinset T).card)
  · apply card_le_card_of_injOn (a.col k) _
      (fun _ hy _ hz => a.col_inj k (mem_filter.mp hy).1 (mem_filter.mp hz).1)
    intro y hy
    obtain ⟨hy,he⟩ := mem_filter.mp hy
    obtain ⟨hu,hv⟩ := mem_product.mp hx
    obtain ⟨hw,hz⟩ := mem_product.mp hy
    apply Fintype.mem_piFinset.mpr
    intro i
    have ha := a.code.split_align le_rfl (a.decode hw).1 (a.decode hz).1
      (a.decode hu).1 (a.decode hv).1 (by simpa only [(a.decode hw).2,(a.decode hz).2,
        (a.decode hu).2,(a.decode hv).2,Prod.mk.eta] using he.symm.1) (mem_univ i)
    simpa only [T,col,Prod.swap_prod_mk,mem_insert,mem_singleton] using
      a.code.lock (a.code.precision k) (a.decode hw).1 (a.decode hz).1
        (a.decode hu).1 (a.decode hv).1 ha (mem_univ i)
  · rw [Fintype.card_piFinset]
    have ht (i : Fin a.m) : (T i).card ≤ 2 := (card_insert_le _ _).trans (by simp)
    simpa using prod_le_prod (s := univ) (fun i _ => ht i)

end Kit

end Erdos749.Pulse
