import Erdos749.QuintCrowd

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Quint

/-! Weighted row sums in the centred basis. Main transfers with a
common free vertex are accounted for separately from direct transfers. -/

variable {X Y S T : V} {n i : ℕ} {a : Coin} {δ ε : ℝ} {B : Finset V}

def tail (X : V) (Y : V) := Y \ X
def shared (X Y : V) := X ∩ Y
def pay (a : Coin) (δ : ℝ) (X Y : V) := wt a (tail X Y) * charge δ Y
def loose_fee (a : Coin) (δ : ℝ) (A X Y : V) :=
  if Rest A (tail X Y) then pay a δ X Y else 0
def direct (a : Coin) (δ : ℝ) (X Y : V) :=
  if Main X (tail X Y) then pay a δ X Y else 0
def bus (a : Coin) (δ : ℝ) (X : V) (i : ℕ) (Y : V) :=
  if shared X Y = {i} ∧ Main (X.erase i) (tail X Y) then pay a δ X Y else 0

lemma pay_pos (h : Control a δ ε) (X Y) : 0 ≤ pay a δ X Y :=
  mul_nonneg (wt_pos _ _) (h.pos.le.trans (weights h Y).1)

lemma pay_le (h : Control a δ ε) (X Y) : pay a δ X Y ≤ wt a (tail X Y) :=
  mul_le_of_le_one_right (wt_pos _ _) (weights h Y).2

lemma tail_cover (X Y) : shared X Y ∪ tail X Y = Y := by
  ext i
  simp only [shared,tail,mem_union,mem_inter]
  exact ⟨fun h => h.elim And.right (fun e => (mem_sdiff.mp e).1),
    fun h => if g : i ∈ X then Or.inl ⟨g,h⟩ else Or.inr (mem_sdiff.mpr ⟨h,g⟩)⟩

lemma tail_size (X Y) : (shared X Y).card + (tail X Y).card = Y.card := by
  rw [← card_union_of_disjoint (show Disjoint (shared X Y) (tail X Y) from
    disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp hj).2 (mem_inter.mp hi).1), tail_cover]

lemma slice_inj {A : V} (f : ∀ F ∈ B, shared X F = A) :
    Set.InjOn (tail X) ↑B := by
  intro F hF G hG he
  rw [← tail_cover X F,← tail_cover X G,f F hF,f G hG,he]

lemma loose_cost (h : Control a δ ε) (hx : X.card ≤ 5) {A : V} (hn : A.card ≤ 5)
    (ha : wt a A ≠ 0) : ∑ Y ∈ B, loose_fee a δ A X Y ≤ 12800*ε := by
  simp only [loose_fee,← sum_filter]
  let D := B.filter fun Y => Rest A (tail X Y)
  have he (Y) (_ : Y ∈ D) : shared X Y ∈ X.powerset := mem_powerset.mpr inter_subset_left
  rw [← sum_fiberwise_of_maps_to he]
  have hf (T : V) : ∑ Y ∈ D with shared X Y = T, pay a δ X Y ≤ 400*ε := by
    let C := D.filter (fun Y => shared X Y = T)
    have hi := slice_inj (B := C) (X := X) (A := T) (fun _ hy => (mem_filter.mp hy).2)
    have hp : ∀ F ∈ C.image (tail X), Rest A F := by
      intro F hF
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hF
      exact (mem_filter.mp (mem_filter.mp hu).1).2
    have hu := residual h hn ha hp
    rw [sum_image hi] at hu
    exact (sum_le_sum (fun _ _ => pay_le h X _)).trans hu
  apply le_trans (sum_le_sum fun T _ => hf T)
  rw [sum_const,nsmul_eq_mul,card_powerset]
  have hs : ((2^X.card:ℕ):ℝ) ≤ 32 := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hx)
  linarith [mul_le_mul_of_nonneg_right hs h.positive.le]

lemma main_bound (h : Control a δ ε) (hb : ∀ F ∈ B, Main X F) :
    ∑ F ∈ B, wt a F ≤ 2-120*δ := by
  have ht := h.small
  have hz := h.pos
  rcases B.eq_empty_or_nonempty with he|⟨F,hF⟩
  · rw [he,sum_empty]; linarith
  obtain ⟨n,hn,_⟩ := hb _ hF
  have hh (Y) (hy : Y ∈ B) : Core n Y := by
    obtain ⟨m,hm,hg⟩ := hb _ hy
    rwa [hn.1.1.unique hm.1.1 hn.nonempty]
  apply (pair_price hh).trans
  have hp : 0 ≤ a.total n := sum_nonneg fun _ _ => a.prob_pos _ _
  nlinarith [h.total n,mul_nonneg hz.le (sub_nonneg.mpr ht)]

lemma main_slice (h : Control a δ ε) (hf : ∀ Y ∈ B, Main X (tail X Y))
    (hg : ∀ Y ∈ B, shared X Y = T) :
    ∑ Y ∈ B, wt a (tail X Y) ≤ 2-120*δ := by
  rw [← sum_image (slice_inj hg)]
  refine main_bound (X := X) h fun F hF => ?_
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hF
  exact hf u hu

lemma direct_cost (h : Control a δ ε) (hb : ∀ Y ∈ B, Y.card ≤ 5) :
    ∑ Y ∈ B, direct a δ X Y ≤ if X.card = 4 then 2-40*δ else 0 := by
  simp only [direct,← sum_filter]
  split
  next f =>
    let D := B.filter (fun Y => Main X (tail X Y))
    let small := D.filter (fun Y => shared X Y = ∅)
    let along := fun i => D.filter (fun Y => shared X Y = {i})
    have hd {Y} (hy : Y ∈ D) : Main X (tail X Y) := (mem_filter.mp hy).2
    have first : ∑ Y ∈ small, pay a δ X Y ≤ 2-120*δ :=
      (sum_le_sum fun _ _ => pay_le h X _).trans (main_slice h
        (fun _ hy => hd (mem_filter.mp hy).1) (fun _ hy => (mem_filter.mp hy).2))
    have second (i : ℕ) : ∑ Y ∈ along i, pay a δ X Y ≤ 8*δ*(2-120*δ) := by
      have hh := main_slice (B := along i) (T := {i}) (X := X) h
        (fun _ hy => hd (mem_filter.mp hy).1) (fun _ hy => (mem_filter.mp hy).2)
      apply le_trans _ (mul_le_mul_of_nonneg_left hh
        (by have := h.pos; positivity : 0 ≤ 8*δ))
      rw [Finset.mul_sum]
      apply sum_le_sum
      intro Y hY
      obtain ⟨hy,e⟩ := mem_filter.mp hY
      obtain ⟨_,_,hF⟩ := hd hy
      have hY' : Y.card = 5 := by
        have := tail_size X Y
        rw [e,card_singleton,hF.2] at this
        omega
      rw [pay,mul_comm]
      apply mul_le_mul_of_nonneg_right _ (wt_pos a _)
      rw [charge,ite_eq_left hY']
      split <;> linarith [h.pos]
    have big : ∑ Y ∈ D.filter (fun Y => shared X Y ≠ ∅), pay a δ X Y ≤
        ∑ i ∈ X, ∑ Y ∈ along i, pay a δ X Y := by
      have q (Y) (hy : Y ∈ D.filter (fun Y => shared X Y ≠ ∅)) :
          ∃ i ∈ X, shared X Y = {i} := by
        obtain ⟨p,hne⟩ := mem_filter.mp hy
        obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hne
        obtain ⟨_,_,hF⟩ := hd p
        have h₀ := hb _ (mem_filter.mp p).1
        exact ⟨i,(mem_inter.mp hi).1,(eq_of_subset_of_card_le (singleton_subset_iff.mpr hi)
          (by rw [card_singleton]; have := hF.2; have := tail_size X Y; omega)).symm⟩
      let C := D.filter (fun Y => shared X Y ≠ ∅)
      have ex (Y) : ∃ i, Y ∈ C → i ∈ X ∧ shared X Y = {i} := by
        by_cases z : Y ∈ C
        · obtain ⟨i,hi,e⟩ := q _ z; exact ⟨i,fun _ => ⟨hi,e⟩⟩
        · exact ⟨0,fun hh => (z hh).elim⟩
      choose t ht using ex
      rw [← sum_fiberwise_of_maps_to (s := C) (t := X) (g := t) (fun Y hy => (ht _ hy).1)]
      exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg
        (fun Y hy => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hy).1).1,
          (ht _ (mem_filter.mp hy).1).2.trans (by rw [(mem_filter.mp hy).2])⟩)
        (fun _ _ _ => pay_pos h X _)
    change ∑ Y ∈ D, pay a δ X Y ≤ _
    rw [← sum_filter_add_sum_filter_not D (fun Y => shared X Y = ∅)]
    have b := big.trans (sum_le_sum (s := X) fun i _ => second i)
    rw [sum_const,nsmul_eq_mul,f,Nat.cast_ofNat] at b
    change (∑ Y ∈ small, pay a δ X Y) + _ ≤ _
    apply (add_le_add first b).trans
    nlinarith [h.pos]
  next f =>
    apply le_of_eq
    refine sum_eq_zero fun Y hY => ?_
    obtain ⟨_,hc,_⟩ := (mem_filter.mp hY).2
    exact (f hc.2).elim

end Erdos749.Moment.Quint
