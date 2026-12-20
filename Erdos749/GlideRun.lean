import Erdos749.GlidePrune
import Erdos749.CascadeCompact

open Finset Real Filter AdditiveCombinatorics Erdos749.Cascade
open scoped Classical Topology
noncomputable section
namespace Erdos749.Glide

namespace Plan
variable (a : Plan) (R : a.Matrix) {k l : ℕ} {X : Book}

def pages (X : Book) : Book := fun k => (X k).image ((lens a).write R k)
abbrev outSize := ambient (a.D+3)

lemma adjust (hk : X k ⊆ a.full k) : (pages a R X k).card = (X k).card :=
  card_image_of_injOn fun _ hu _ hv he =>
    (lens a).write_inj (raw a (hk hu)) (raw a (hk hv)) he

lemma decode {x : Link} (hx : x ∈ Cascade.pairs (pages a R X) k l) :
    ∃ y ∈ Cascade.pairs X k l, (lens a).send R k l y = x := by
  obtain ⟨hu,hv⟩ := mem_product.mp hx
  obtain ⟨u,hu,heu⟩ := mem_image.mp hu
  obtain ⟨v,hv,hev⟩ := mem_image.mp hv
  exact ⟨(u,v),mem_product.mpr ⟨hu,hv⟩,Prod.ext heu hev⟩

lemma through {t : ℕ} (hl : l ≤ k) (hm : Cascade.pairs X k l ⊆ a.whole k l)
    (ht : ∀ x ∈ Cascade.pairs X k l, ((lens a).group R k l (Cascade.pairs X k l) x).card ≤ t) :
    ∀ x ∈ Cascade.pairs (pages a R X) k l, freq (0 : Row (outSize a)) (pages a R X) k l x ≤ t := by
  intro x hx
  obtain ⟨z,hz,rfl⟩ := decode a R hx
  let G := (lens a).group R k l (Cascade.pairs X k l) z
  have hh : fibre (0 : Row (outSize a)) k l (Cascade.pairs (pages a R X) k l)
      ((lens a).send R k l z) ⊆ G.image ((lens a).send R k l) := by
    intro w hw
    obtain ⟨hw,h⟩ := mem_filter.mp hw
    obtain ⟨y,hy,rfl⟩ := decode a R hw
    have hu := full_fits a k l _ (hm hz)
    have hv := full_fits a k l _ (hm hy)
    have hp : fieldSize a ≤ outSize a :=
      (range_bound a).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
        (ambient_bounds (a.D+3)).2.1.le)
    exact mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,(lens a).transfer hp hl hu.1 hv.1 hu.2 hv.2 h⟩,rfl⟩
  exact (card_le_card hh).trans (card_image_le.trans (ht z hz))

def state (N : ℕ) : State := ⟨a.J,N,2,fun _ _ => 0⟩

lemma publish {N : ℕ} (h : ∀ k ≥ a.J, k ≤ N → a.Chosen R k (X k)) :
    Stock (a.state N) (0 : Row a.outSize) (a.pages R X) a.e (a.D+3) (a.e-a.net) 0 4 := by
  have ht (k : ℕ) (hk : a.J ≤ k) (hk' : k ≤ N) : (a.pages R X k).card ≤ 2^(a.e*k) := by
    have hu := (h _ hk hk').sub
    rw [a.adjust R hu]
    apply (card_le_card hu).trans
    rw [a.supply hk]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.sub_le _ _) (a.total hk))
  constructor
  · intro k _ y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact (a.lens.small_write R k u).mono a.range_bound
  · intro k hk
    have hu := h k hk.1 hk.2
    rw [a.adjust R hu.sub,Nat.sub_sub_self a.net_bounds.2]
    exact hu.many
  · exact fun k hk => ht _ hk.1 hk.2
  · intro k hk
    have hu := h k hk.1 hk.2
    have hb : Cascade.pairs X k k ⊆ a.whole k k := product_subset_product hu.sub hu.sub
    apply a.through R le_rfl hb
    intro x hx
    apply le_trans _ (a.diagonal hk.1 (hb hx))
    exact card_le_card fun _ hy => mem_filter.mpr
      ⟨hb (mem_filter.mp hy).1,(mem_filter.mp hy).2.1.1⟩
  · intro k l hl
    have hX := h k hl.left.1 hl.left.2
    have hY := h l hl.right.1 hl.right.2
    exact a.through R hl.2.1.le (product_subset_product hX.sub hY.sub)
      (fun _ hx => a.cap_band (mem_Ico.mpr ⟨hl.1,hl.2.1⟩) hX hY hx)
  · intro k l hl _ _
    simpa [Cascade.mass,Cascade.weight,power,state] using ht k hl.left.1 hl.left.2

theorem finite_choice (N : ℕ) :
    ∃ X : Book, Stock (a.state N) (0 : Row a.outSize) X a.e (a.D+3) (a.e-a.net) 0 4 := by
  obtain ⟨R,hr⟩ := a.rows N
  choose! X hX using fun k (hk : a.J ≤ k) (hk' : k ≤ N) =>
    a.choose_words hk (hr k hk hk')
  exact ⟨a.pages R X,a.publish R hX⟩

theorem growth :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 4) ∧
      ∀ α : ℝ, α*((a.D+3+4:ℕ):ℝ) < a.net →
        ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  apply geometric_growth (L := a.J) (by omega) a.net_bounds.1
  intro N
  obtain ⟨X,hX⟩ := a.finite_choice N
  refine ⟨seq (a.state N) (0 : Row a.outSize) X, cap hX (by change 4 ≤ 2*2; decide),?_⟩
  intro k hk hk'
  simpa only [Nat.sub_sub_self a.net_bounds.2,radixFor,← pow_mul] using
    prefix_size hX (k := k) ⟨hk,hk'⟩

end Plan

/-- Two jumping prime lanes and continuous physical clocks at ordered cap four. -/
theorem power_growth {α : ℝ} (hα : α < 46028937/100000000) :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 4) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^α ≤ ((Erdos749.box A N).card : ℝ) := by
  obtain ⟨e,he⟩ := exists_nat_gt ((65+9*α)/(2*(c-α)))
  let a : Plan := ⟨max e 16384, le_max_right _ _⟩
  obtain ⟨A,hi,hb,hg⟩ := a.growth
  refine ⟨A,hi,hb,hg α ?_⟩
  have f : (65+9*α)/(2*(c-α)) < a.e :=
    he.trans_le (by exact_mod_cast (show e ≤ a.e from le_max_left _ _))
  have g : α < c := hα
  rw [div_lt_iff₀ (by linarith : 0 < 2*(c-α))] at f
  have r : (↑⌊2*(a.e:ℝ)*c⌋₊:ℝ) ≤ a.net + 64 := by
    exact_mod_cast (by unfold Plan.net; omega : ⌊2*(a.e:ℝ)*c⌋₊ ≤ a.net+64)
  unfold Plan.D
  push_cast
  linarith [Nat.lt_floor_add_one (2*(a.e:ℝ)*c)]

theorem cap_four :
    ∃ A : Set ℕ, A.Infinite ∧ (∀ t, sumRep A t ≤ 4) ∧
      ∀ᶠ N : ℕ in atTop, (N:ℝ)^(46028936/100000000:ℝ) ≤
        ((Erdos749.box A N).card : ℝ) := power_growth (by norm_num)

end Erdos749.Glide
