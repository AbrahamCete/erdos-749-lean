import Erdos749.JettyTransit

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}
variable {L Q C : ℕ} {u v : Bool} {P : Shell n k} {R : Shell l j}
variable {U V : Word n} {Y : Finset ℕ}

variable {K : ℕ → ℕ}
variable {F : Fleet K} {z : Word n}

variable {b₀ B : ℝ}

variable {A : ℕ → ℕ}

def lots (A : ℕ → ℕ) (n : ℕ) := flock n (A n)

structure Active (A : ℕ → ℕ) (n L : ℕ) (B : ℝ) : Prop where
  ready : Ready n L B
  many : 0 < A n
  few : A n ≤ purse n

lemma Active.scale (h : Active A n L B) (hB : 0 < B) :
    Scale (lane n) (lots A n) B := h.ready.scale h.many h.few hB

lemma Active.short (h : Active A n L B) : lots A n ≤ purse n ^ 3 :=
  flock_short h.ready.old (by have := h.ready.rich;omega) h.many h.few

lemma office_routine (h : Ready n L B) (hs : Scale (lane n) k B) :
    Routine (lane n) (office n) := by
  refine ⟨le_trans (local_number _) ?_,fun _ hw => local_sizes h.old hs hw⟩
  apply le_trans (Nat.mul_le_mul_left 4 (show n+1 ≤ 2^(epoch n+1) from epoch_gt _))
  rw [show 4 = 2^2 by decide, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := h.cheap;omega)

structure Result (F : Fleet K) (P : Shell n k) (p Q C L : ℕ) (b₀ : ℝ) : Prop where
  licence : Licensed P L
  size : (P.store (fabric n)).card ≤ 4*p*2^n
  coverage : (lost (P.store (fabric n)):ℝ) ≤ localMiss Q (8*C) p * 4^n
  self : ∀ z, (mixed (P.store (fabric n)) (P.store (fabric n)) z : ℝ) ≤
    32*C*tempo (lane n).width
  close : ∀ z, ((near F P z).card:ℝ) ≤ 200002 * levy b₀ L * tempo (lane n).width

def policy (A : ℕ → ℕ) (Q C L : ℕ) (b₀ B : ℝ) :
    Foresight.Rule (fun n => Shell n (lots A n)) :=
  fun n F P => if Active A n L B then Result F P (A n) Q C L b₀ else P = quiet n (lots A n)

lemma local_policy (A : ℕ → ℕ) (Q C L : ℕ) (b₀ B : ℝ) (n : ℕ)
    (F G : Fleet (lots A)) (h : ∀ l < n, F l = G l) (P : Shell n (lots A n))
    (hr : policy A Q C L b₀ B n F P) :
    policy A Q C L b₀ B n G P := by
  unfold policy at *
  split at hr
  · rw [ite_eq_left (by assumption)]
    exact ⟨hr.licence,hr.size,hr.coverage,hr.self,fun z => by
      rw [← near_congr h]; exact hr.close z⟩
  · rwa [ite_eq_right (by assumption)]

lemma enclosed {F : Fleet (lots A)} {P : Shell n (lots A n)}
    (hr : policy A Q C L b₀ B n F P) : Sealed P L := by
  unfold policy at hr
  split at hr
  · exact Or.inr hr.licence
  · exact Or.inl hr

lemma drawing {F : Fleet (lots A)} (hF : earlier L F n)
    (hs : Stock Q C b₀ B) (hb : 1 ≤ b₀) (hL : Fee b₀ B L)
    (h : Active A n L B) :
    Foresight.Obtainable (rate (lots A)) (32*b₀) n (policy A Q C L b₀ B n F) := by
  have hr := h.ready
  have hd := h.scale hs.Bpos
  have hn := hr.old
  obtain ⟨Ω,inst,inh,f,v,hv,hq,hsize,hcap,hsource⟩ :=
    hs.supply _ hr.enough _ _ (buy hr hF hd)
  have ho : ∀ W ∈ office n, ∀ t,
      Light (fun i => (mixed W (f i) t : ℝ)) b₀ (B*demand (lane n).width W) :=
    fun W hw => hsource W (Or.inl (office_part F n hw))
  refine ⟨Dice Ω n (lots A n),inferInstance,inferInstance,Splice.print (lane n) f,?_,
    rate_light hb hs.Bpos hd hr.cost_le ho⟩
  have h1 := routine hd hL hs.bpos hs.Bpos (office_routine hr hd) ho
  have h2 := forward hr hF hs.bpos hs.Bpos h.short hsource
  have hc : 0 < 8*C := Nat.mul_pos (by decide) hs.cpos
  obtain ⟨hm,hcash⟩ := flock_mass hn hc h.many hq
  have hp : 0 < localMiss Q (8*C) (A n) := by
    have := hs.qpos
    have := h.many
    unfold localMiss
    positivity
  have h3 := paint_law (fabric n) (fabric_size hn) hsize hcap (fabric_opp hn) hm hp hcash
  apply ((h1.both (h2.both h3)).weaken (by norm_num : (1:ℝ)/8+(3/8+1/4) ≤ 3/4)).mono
  intro w hw
  rw [policy,ite_eq_left h]
  refine ⟨⟨hn,flock_pos ..,h.short,hw.1⟩,?_,hw.2.2,?_,near_count hw.2.1 hr hF hs.bpos⟩
  · exact ((Splice.print (lane n) f w).store_size _ (fun i => hsize (w.1 i))
      (fabric_size hn)).trans (flock_budget hn h.many hv)
  · exact self_price hr h.short (fun i j => hcap (w.1 i) (w.1 j))


lemma draw {F : Fleet (lots A)}
    (hs : Stock Q C b₀ B) (hb : 1 ≤ b₀) (hL : Fee b₀ B L)
    (h : ∀ i < n, policy A Q C L b₀ B i F (F i)) :
    Foresight.Obtainable (rate (lots A)) (32*b₀) n (policy A Q C L b₀ B n F) := by
  by_cases ha : Active A n L B
  · exact drawing (fun i hi => enclosed (h i hi)) hs hb hL ha
  refine ⟨Unit,inferInstance,inferInstance,fun _ => quiet n (lots A n),?_,?_⟩
  · simp [Safe,prob,policy,ha,tick]
    norm_num
  · intro l t
    simp [zero_rate]

theorem launch (A : ℕ → ℕ) (hs : Stock Q C b₀ B) (hb : 1 ≤ b₀) (hL : Fee b₀ B L) :
    ∃ F : Fleet (lots A), (∀ n, policy A Q C L b₀ B n F (F n)) ∧
      ∀ n ≥ 2, Clear F n (32*b₀) := by
  let _ : ∀ i, Nonempty (Shell i (lots A i)) := fun i => ⟨quiet _ _⟩
  exact Foresight.sequence (by linarith : 0 < 32*b₀) (wait (lots A))
    (local_policy A Q C L b₀ B) (fun _ _ h => draw hs hb hL h)

end Erdos749.Jetty
