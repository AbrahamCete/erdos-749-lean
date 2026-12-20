import Erdos749.KeelLedger

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Keel
open Trellis Harbor Splice Timber Page

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


open Jetty (Ready Near indices index_mem pivot pivot_good crossing gate rung stop hops firstTilt
  laterTilt priceFactor chance charge toll levy)

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ : Mark n} {jₗ : Mark l} {Y : Finset ℕ}
open Jetty (sum_val unique_residue lift_fibre)
variable {B b₀ : ℝ} {z : Word n}

open Trident (Flexible)

lemma office_routine (h : Ready n L B) (hs : Scale (lane n) k B) :
    Routine (lane n) (office n) := by
  refine ⟨le_trans (local_number _) ?_,fun _ hw => local_sizes h.old hs hw⟩
  exact Nat.pow_le_pow_right (by decide) (by have := h.cheap;omega)

structure Result (F : Fleet) (P : Plate n) (C L : ℕ) (b₀ : ℝ) : Prop where
  licence : Licensed P L
  coverage : Covers (store P) (store P)
  self : ∀ z, (mixed (store P) (store P) z : ℝ) ≤ 32*C*tempo (lane n).width
  close : ∀ z, ((near F P z).card:ℝ) ≤ factor * levy b₀ L * tempo (lane n).width

def policy (C L : ℕ) (b₀ B : ℝ) : Foresight.Rule Plate :=
  fun n F P => if Ready n L B then Result F P C L b₀ else P = nap n

lemma local_policy (C L : ℕ) (b₀ B : ℝ) (n : ℕ)
    (F G : Fleet) (h : ∀ l < n, F l = G l) (P : Plate n)
    (hr : policy C L b₀ B n F P) :
    policy C L b₀ B n G P := by
  unfold policy at *
  split at hr
  · rw [ite_eq_left (by assumption)]
    exact ⟨hr.licence,hr.coverage,hr.self,fun z => by
      rw [← near_congr h]; exact hr.close z⟩
  · rwa [ite_eq_right (by assumption)]

lemma enclosed (hr : policy C L b₀ B n F P) : Sealed P L := by
  unfold policy at hr
  split at hr
  · exact Or.inr hr.licence
  · exact Or.inl hr

lemma drawing (hF : earlier L F n)
    (hs : Flexible C b₀ B) (hb : 1 ≤ b₀) (hL : Fee b₀ B L)
    (h : Ready n L B) :
    Foresight.Obtainable rate (32*b₀) n (policy C L b₀ B n F) := by
  have hd := scale h hs.Bpos
  have hn := h.old
  obtain ⟨Ω,inst,inh,f,hcover,hcap,hsource⟩ :=
    hs.supply _ (lane n).a h.enough _ (buy h hF hs.Bpos)
  let g := flex (lane n).a ∘ f
  have hg : Source F n b₀ B g := hsource
  have ho : ∀ W ∈ office n, ∀ t,
      Light (fun i => (mixed W (g i) t : ℝ)) b₀ (B*demand (lane n).width W) :=
    fun W hw => hg W (mem_union_left _ hw)
  refine ⟨Mark n → Ω,inferInstance,inferInstance,fun w => g ∘ w,?_,
    rate_light hb hs.Bpos hd h.cost_le ho⟩
  have h1 := routine hd hL hs.bpos hs.Bpos (office_routine h hd) ho
  have h2 := forward h hF hs.bpos hs.Bpos hg
  apply ((h1.both h2).weaken (by norm_num : (1:ℝ)/8+3/8 ≤ 3/4)).mono
  intro w hw
  rw [policy,ite_eq_left h]
  refine ⟨⟨hn,hw.1⟩,?_,?_,near_count hw.2 h hF hs.bpos⟩
  · exact store_complete hn (f ∘ w) (fun i j => hcover (w i) (w j))
  · exact self_price (P := g ∘ w) h (fun i j => hcap (w i) (w j))

lemma draw (hs : Flexible C b₀ B) (hb : 1 ≤ b₀) (hL : Fee b₀ B L)
    (h : ∀ i < n, policy C L b₀ B i F (F i)) :
    Foresight.Obtainable rate (32*b₀) n (policy C L b₀ B n F) := by
  by_cases ha : Ready n L B
  · exact drawing (fun i hi => enclosed (h i hi)) hs hb hL ha
  refine ⟨Unit,inferInstance,inferInstance,fun _ => nap n,?_,?_⟩
  · simp [Safe,prob,policy,ha,tick]
    norm_num
  · intro l t
    simp [zero_rate]

theorem assemble (hs : Flexible C b₀ B) (hb : 1 ≤ b₀) (hL : Fee b₀ B L) :
    ∃ F : Fleet, (∀ n, policy C L b₀ B n F (F n)) ∧ ∀ n ≥ 2, Clear F n (32*b₀) := by
  let _ : ∀ i, Nonempty (Plate i) := fun i => ⟨nap i⟩
  exact Foresight.sequence (by linarith : 0 < 32*b₀) wait
    (local_policy C L b₀ B) (fun _ _ h => draw hs hb hL h)

end Erdos749.Keel
