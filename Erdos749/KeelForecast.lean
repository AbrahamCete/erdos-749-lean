import Erdos749.KeelFibre
import Erdos749.KeelSample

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

lemma stress_bound {D : Lane n} {Ω : Type} [Fintype Ω] {b₀ B : ℝ}
    {f : Ω → Finset (Word D.width)} (hd : Scale D k B) (hB : 0 < B) (hc : 64*B ≤ (2:ℝ)^D.bump)
    (hb : 1 ≤ b₀) {Y : Finset (Word (n-b))}
    (hw : (probe D b Y).card ≤ 2^(D.width-D.a/2))
    (h : ∀ t, Light (fun i => (mixed (probe D b Y) (f i) t : ℝ)) b₀
      (B*demand D.width (probe D b Y)))
    {t : ℝ} (ht : t ≤ ((D.a/2:ℕ):ℝ)/4) (hp : 0 ≤ t) (U V : ℕ) :
    (𝔼 w : Tags k → Ω, exp (t * (scan (sample D f w) b Y U V).card / (32*b₀))) ≤ 3 := by
  have hl := scan_light (k := k) (by linarith : 0 < b₀) h U V
  apply (hl t hp).trans
  refine le_trans (b := exp 1) (exp_le_exp.mpr ((div_le_iff₀ (by linarith)).mpr ?_))
    (by linarith [exp_one_lt_d9])
  have hd' := demand_pos D.width (probe D b Y)
  linarith [scan_low hd hB hc hw ht,
    (show 0 ≤ 64*k*(B*demand D.width (probe D b Y)) by positivity)]

def callsAt (R : Plate l) (U V : Word n) :=
  scan (stamp R) (pivot l n) (trail l n (pivot l n)) U.val V.val

lemma far_ticket (ha : (lane n).a < l) (hu : l ≤ (lane n).b)
    {α : Mark l} (hy : (y:Word l) ∈ launch R α)
    (he : (y:Word (lane n).a) = (U.val:Word (lane n).a)) (hv : agrees iₙ V y) :
    (α,(lane l).front y) ∈ callsAt R U V := by
  have hh := pivot_good ha
  have h := hu.trans (lane n).right
  obtain ⟨hl,hr⟩ := mem_Icc.mp (mem_filter.mp hh).1
  apply scan_mem hl hr (ticket hy) (low_mono h) _ he h (sum_val V y)
  · exact mem_biUnion.mpr ⟨iₙ,mem_univ _,strip (le_max_right ..) (mem_filter.mp hh).2 hu hv⟩
  · rcases le_total (lane l).b (lane n).a with h'|h'
    · exact Or.inl (max_le h' le_rfl)
    exact Or.inr (max_eq_left h')

def rate : Foresight.Cost Plate :=
  fun l n R t => if crossing l n then (callsAt R t.1 t.2).card else 0

lemma wait : Foresight.Delayed (rate) := by
  intro l n h R t
  exact ite_eq_right (fun hc => h.not_ge (hc.1.delay hc.2.2.1.le).le)

lemma zero_rate (l n : ℕ) (t : Foresight.Context n) :
    rate l n (nap l) t = 0 := by
  simp [rate,callsAt,scan,Packet.batch,Packet.query]
  intro _
  ext
  simp

lemma far_single (hn : Mature n) (ha : (lane n).a < l) (hu : l ≤ (lane n).b)
    (hr : Sealed R L)
    (hy : ∀ y ∈ Y, y ∈ shell (store R))
    (he : ∀ y ∈ Y, (y:Word (lane n).a) = (U.val:Word (lane n).a))
    (hv : ∀ y ∈ Y, agrees iₙ V y) :
    Y.card ≤ rate l n R (U,V)*(68*purse n) := by
  rcases Y.eq_empty_or_nonempty with h|⟨y,h⟩
  · simp [h]
  have hl := (hr.opened (mem_shell.mp (hy _ h)).2).ready
  have hc : crossing l n := ⟨hn,hl,ha,hu⟩
  rw [rate,ite_eq_left hc]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 68 (clash_small hn l)))
  apply ticket_bound (R := R) hn hl (hu.trans (lane n).right) (callsAt R U V) _ he hv
  intro x hx
  obtain ⟨ht,hx'⟩ := mem_shell.mp (hy x hx)
  obtain ⟨i,hi⟩ := store_mem.mp hx'
  exact ⟨ht.2, i, hi, far_ticket ha hu hi (he _ hx) (hv _ hx)⟩


lemma rate_light {Ω : Type} [Fintype Ω] {b₀ B : ℝ} (hb : 1 ≤ b₀) (hB : 0 < B)
    (hd : Scale (lane l) (copies l) B) (hc : 64*B ≤ (2:ℝ)^(lane l).bump)
    {f : Ω → Finset (Word (lane l).width)}
    (h : ∀ W ∈ office l, ∀ t, Light (fun i => (mixed W (f i) t : ℝ)) b₀
      (B*demand (lane l).width W)) :
    Foresight.LightStep (rate) (32*b₀) l
      (fun w : Mark l → Ω => f ∘ w) := by
  intro n t
  by_cases hn : crossing l n
  · have hh₀ := hn
    obtain ⟨he,hl,ha,hu⟩ := hh₀
    have hh := pivot_good ha
    have hh' := scheduled he (hu.trans (lane n).right) ha.le
    have hw := probe_bound hl hh' hh
    have ht := he.old_tilt ha.le (hu.trans (lane n).right) hl
    simp only [rate,ite_eq_left hn,callsAt]
    exact stress_bound hd hB hc hb hw (h _ (probe_in hh' hh)) ht (sqrt_nonneg _) _ _
  · simp only [rate,ite_eq_right hn,Nat.cast_zero,mul_zero,zero_div,exp_zero]
    rw [expect_eq_sum_div_card,sum_const,nsmul_eq_mul,mul_one]
    by_cases h : ((univ : Finset (Mark l → Ω)).card : ℝ) = 0
    · rw [h,zero_div];norm_num
    rw [div_self h];norm_num

end Erdos749.Keel
