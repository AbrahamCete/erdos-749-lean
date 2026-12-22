import Erdos749.NarrowsWatch

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Roof roof attic lifts Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {R : Plate l} {F : Fleet} {A : Set ℕ} {b₀ B : ℝ}
  {W : Finset (Word (desk n).width)}

open Shoal (Tariff short_routine)

structure Result (A : Set ℕ) (F : Fleet) (C L : ℕ) (b₀ : ℝ) (P : Plate n) : Prop where
  licence : Licensed P L
  cover : Fjord.Deck (coverCap C n) (store P)
  watch : Lookout A F L b₀ P
  calm : ∀ i, Bound (P i) (P i) C
  raw : ∃ S : Mark n → Finset (Face n), P = outfit n ∘ S ∧ ∀ i j, Page.Covers (S i) (S j)

/-- All short, local and forward tests for one entire cluster are
met simultaneously. There are no retroactive tests to maintain. -/
theorem drawing (ha : Roof K A) (hs : Flexible C b₀ B) (hL : Tariff b₀ B L)
    (h : Ready n K L B) (sn : Start n) (F : Fleet) :
    ∃ P : Plate n, Result A F C L b₀ P := by
  have hd := scale h hs.Bpos
  have hn := h.old
  obtain ⟨Ω,inst,inh,f,hcover,hcap,hsource⟩ :=
    hs.supply n h.enough _ (buy ha h sn F hs.Bpos)
  let g := outfit n ∘ f
  have hg : Source A F n L b₀ B g := hsource
  have ho : ∀ W ∈ office n, ∀ t,
      Light (fun i => (mixed W (g i) t : ℝ)) b₀ (B*demand (desk n).width W) :=
    fun W hw => hg W (mem_union_left _ hw)
  have he : 2 ≤ (desk n).a := by have := hn.low_mask;unfold lo at this;have := pitch_pos n;omega
  have h1 := Keel.routine hd hL.toFee hs.bpos hs.Bpos (office_routine h hd) ho
  have h2 := short_routine hd he hL hs.bpos hs.Bpos h.cost_le (office_routine h hd) ho
  have h3 := forward ha h sn hs.bpos hs.Bpos hg
  obtain ⟨w,⟨hl,hr⟩,hw⟩ := ((h1.both h2).both h3).choose (by norm_num)
  refine ⟨g ∘ w,⟨hn,hl,hr⟩,Fjord.deck_of ?_ ?_,hw,fun i => hcap (w i) (w i),
    f ∘ w,rfl,fun i j => hcover (w i) (w j)⟩
  · exact store_complete hn (f ∘ w) (fun i j => hcover (w i) (w j))
  exact store_bound (P := g ∘ w) hn (fun i j => hcap (w i) (w j))

def Rule (A : Set ℕ) (K C L : ℕ) (b₀ B : ℝ) (F : Fleet) (P : Plate n) :=
  if Ready n K L B ∧ Start n then Result A F C L b₀ P else P = nap n

def Coherent (A : Set ℕ) (K C L : ℕ) (b₀ B : ℝ) (F : Fleet) :=
  ∀ n, Rule A K C L b₀ B F (F n)

lemma local_rule {G : Fleet} (he : ∀ l < n, G l = F l)
    (h : Rule A K C L b₀ B F P) : Rule A K C L b₀ B G P := by
  unfold Rule at *
  split at h
  · rw [ite_eq_left (by assumption)]
    refine ⟨h.licence,h.cover,?_,h.calm,h.raw⟩
    intro l hl θ
    have hh := he l (patrol_mem.mp hl).1.2
    rw [hh]
    apply h.watch
    rwa [patrol_mem,← hh,← patrol_mem]
  rwa [ite_eq_right (by assumption)]

theorem assemble (ha : Roof K A) (hs : Flexible C b₀ B) (hL : Tariff b₀ B L) :
    ∃ F, Coherent A K C L b₀ B F := by
  have h (n : ℕ) (F : Fleet) : ∃ P : Plate n, Rule A K C L b₀ B F P := by
    unfold Rule
    by_cases h : Ready n K L B ∧ Start n
    · simp only [ite_eq_left h]
      exact drawing ha hs hL h.1 h.2 F
    exact ⟨nap n,by simp [h]⟩
  choose f hf using h
  obtain ⟨F,hF⟩ := Larch.weave nap f
  refine ⟨F,fun n => ?_⟩
  obtain ⟨G,he,hn⟩ := hF n
  rw [hn]
  exact local_rule he (hf n G)

lemma Coherent.at_start (h : Coherent A K C L b₀ B F)
    (hn : Ready n K L B) (sn : Start n) : Result A F C L b₀ (F n) := by
  simpa only [Rule,ite_eq_left (And.intro hn sn)] using h n

lemma Coherent.active (h : Coherent A K C L b₀ B F) (hy : y ∈ house A (F l)) :
    Ready l K L B ∧ Start l ∧ Result A F C L b₀ (F l) := by
  have hl := h l
  unfold Rule at hl
  split at hl
  · exact ⟨(by assumption : Ready l K L B ∧ Start l).1,
      (by assumption : Ready l K L B ∧ Start l).2,hl⟩
  rw [hl,house_empty] at hy
  exact (notMem_empty _ hy).elim

end Erdos749.Narrows
