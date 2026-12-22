import Erdos749.BeaconTariff

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Beacon
open Trellis Trident
open Packets.Lift (Slopes)


variable {a b c d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

open Real (exp log)
variable [NeZero N] {b B : ℝ} {C J : ℕ} {A : Finset (Finset (ZMod N))}

lemma budget_size (hm : 1 ≤ m) (hu : N ≤ 4^(m+1)) (h : Sized m A ∅) (s : A) :
    log (Fintype.card (A × ZMod N)) ≤ 5*m := by
  let : Nonempty A := ⟨s⟩
  have hh : Fintype.card (A × ZMod N) ≤ 2^(5*m) := by
    rw [Fintype.card_prod,Fintype.card_coe,ZMod.card]
    refine (Nat.mul_le_mul h.ordinary hu).trans ?_
    rw [show (4:ℕ) = 2^2 from rfl,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have he : (Fintype.card (A × ZMod N) : ℝ) ≤ 2^(5*m) := by exact_mod_cast hh
  apply (Real.log_le_log (by positivity) he).trans
  rw [Real.log_pow]
  push_cast
  exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])

/-- An interpolation patch and two dense opposite ports, all of which
respond to *every* translate of every menu item. -/
theorem Source.bridge (h : Source C J b B) (hm : 100000000 ≤ m) (hl : 4^m ≤ N)
    (hu : N ≤ 4^(m+1)) (ha : Sized m A ∅) :
    ∃ (P : Finset (ZMod N)) (g : Bool → Finset (ZMod N)),
      Page.Covers P P ∧ Bound P P C ∧ (∀ e, g e ⊆ P) ∧ (∀ e, N ≤ J*(g e).card^2) ∧
      Bound (g false) (g true) 1 ∧
      ∀ X ∈ A, ∀ z, tilt m (demand m X) * mixed X P z ≤
        b*(5*m) + B*(m+demand m X) := by
  obtain ⟨Ω,i,j,f,g,hf,hg⟩ := h.supply m N hm hl hu A ha
  have hh : Meter m f A b B := hg
  obtain ⟨w,hw⟩ := hh.pick (Q:=A × ZMod N) h.bpos h.Bpos (fun q => q.1.1) Prod.snd
    (fun q => q.1.2)
  refine ⟨f w,fun e => g e w,hf.cover w w,hf.cap w w,fun e => hf.inside e w,
    fun e => hf.mass e w,hf.opposite w w,?_⟩
  intro X hx z
  exact (hw (⟨X,hx⟩,z)).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (budget_size (by omega) hu ha ⟨X,hx⟩) h.bpos.le) _)

omit [NeZero N] in
lemma thin_power (hm : 1 ≤ m) (_hr : 1 ≤ r) (X : Finset (ZMod N))
    (h : X.card^r ≤ (2^m)^r*m^(r-1)) :
    demand m X ^ r ≤ (m : ℝ)^(r-1) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  rw [demand,max_def]
  split
  · rw [div_pow,div_le_iff₀ (by positivity),mul_comm]
    exact_mod_cast h
  · exact (pow_le_one₀ (by positivity)
      (div_le_self (by norm_num) (one_le_pow₀ (by norm_num)))).trans (one_le_pow₀ hm')

omit [NeZero N] in
lemma discount (hm : 1 ≤ m) (hr : 1 ≤ r) {D : ℝ} (hd : 0 < D)
    (h : D^r ≤ (m : ℝ)^(r-1)) : D ≤ m ∧ log m ≤ r*tilt m D := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp := zero_lt_one.trans_le hm'
  have hu : D ≤ m := le_of_pow_le_pow_left₀ (by omega : r ≠ 0) hp.le
    (h.trans (pow_le_pow_right₀ hm' (by omega)))
  have he : (m:ℝ) ≤ ((m:ℝ)/D)^r := by
    rw [div_pow,le_div_iff₀ (by positivity)]
    apply (mul_le_mul_of_nonneg_left h hp.le).trans
    rw [← pow_succ',Nat.sub_add_cancel hr]
  refine ⟨hu,?_⟩
  rw [tilt,← Real.log_pow]
  exact Real.log_le_log hp (he.trans (by gcongr; linarith))

theorem Source.thin (h : Source C J b B) (hm : 100000000 ≤ m) (hl : 4^m ≤ N)
    (hu : N ≤ 4^(m+1)) (ha : Sized m A ∅) :
    ∃ (P : Finset (ZMod N)) (g : Bool → Finset (ZMod N)),
      Page.Covers P P ∧ Bound P P C ∧ (∀ e, g e ⊆ P) ∧ (∀ e, N ≤ J*(g e).card^2) ∧
      Bound (g false) (g true) 1 ∧
      ∀ X ∈ A, ∀ r : ℕ, 1 ≤ r → X.card^r ≤ (2^m)^r*m^(r-1) →
        ∀ z, log m * mixed X P z ≤ (5*b+2*B)*r*m := by
  obtain ⟨P,g,hf,hc,hi,hg,ho,hq⟩ := h.bridge hm hl hu ha
  refine ⟨P,g,hf,hc,hi,hg,ho,?_⟩
  intro X hx r hr hh z
  obtain ⟨hd,ht⟩ := discount (by omega) hr (cost_pos m X) (thin_power (by omega) hr X hh)
  calc
    _ ≤ (r*tilt m (demand m X))*mixed X P z :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ ≤ (r:ℝ)*(b*(5*m) + B*(m+m)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hq X hx z).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (add_le_add_right hd _) h.Bpos.le) _)) (by positivity)
    _ = _ := by ring

end Erdos749.Beacon
