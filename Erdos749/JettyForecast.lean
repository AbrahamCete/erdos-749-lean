import Erdos749.JettyFibre
import Erdos749.ForesightSequence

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

abbrev Fleet (K : ℕ → ℕ) := ∀ n : ℕ, Shell n (K n)
def state (F : Fleet K) : State := fun n => (F n).store (fabric n)

def pivot (l n : ℕ) := max (lane l).b (lane n).a

lemma pivot_good (ha : (lane n).a < l) : pivot l n ∈ spots l :=
  station (le_max_left ..) (max_le (lane l).right ha.le) ((high_edge l).max (low_edge n))

def callsAt (R : Shell l j) (U V : Word n) :=
  scan R (pivot l n) (panel white (pivot l n) l) U.val V.val

lemma far_ticket (ha : (lane n).a < l) (hu : l ≤ (lane n).b)
    {α : Tags j} (hy : (y:Word l) ∈ R.layer (fabric l) α)
    (he : (y:Word (lane n).a) = (U.val:Word (lane n).a)) (hv : agrees u V y) :
    (α,(lane l).front y) ∈ callsAt R U V := by
  have hh := pivot_good ha
  have h := hu.trans (lane n).right
  obtain ⟨hl,hr⟩ := mem_Icc.mp (mem_filter.mp hh).1
  apply scan_mem hl hr (R.ticket _ hy) (low_mono h) _ he h (sum_val V y)
  · exact white_trim (le_max_right ..) (mem_filter.mp hh).2 hu hv
  · rcases le_total (lane l).b (lane n).a with h'|h'
    · exact Or.inl (max_le h' le_rfl)
    exact Or.inr (max_eq_left h')

def crossing (l n : ℕ) := Mature n ∧ Mature l ∧ (lane n).a < l ∧ l ≤ (lane n).b

def rate (K : ℕ → ℕ) : Foresight.Cost (fun n => Shell n (K n)) :=
  fun l n R t => if crossing l n then (callsAt R t.1 t.2).card else 0

lemma wait (K : ℕ → ℕ) : Foresight.Delayed (rate K) := by
  intro l n h R t
  exact ite_eq_right (fun hc => h.not_ge (hc.1.delay hc.2.2.1.le).le)

lemma zero_rate (K : ℕ → ℕ) (l n : ℕ) (t : Foresight.Context n) :
    rate K l n (quiet l (K l)) t = 0 := by
  simp [rate,callsAt,scan,Packet.batch,Packet.query]
  intro _
  ext
  simp

lemma far_single (hn : Mature n) (ha : (lane n).a < l) (hu : l ≤ (lane n).b)
    {R : Shell l (K l)} (hr : Sealed R L)
    (hy : ∀ y ∈ Y, y ∈ shell (R.store (fabric l)))
    (he : ∀ y ∈ Y, (y:Word (lane n).a) = (U.val:Word (lane n).a))
    (hv : ∀ y ∈ Y, agrees u V y) :
    Y.card ≤ rate K l n R (U,V)*(68*purse n) := by
  rcases Y.eq_empty_or_nonempty with h|⟨y,h⟩
  · simp [h]
  have hl := (hr.opened (mem_shell.mp (hy _ h)).2).ready
  have hc : crossing l n := ⟨hn,hl,ha,hu⟩
  rw [rate,ite_eq_left hc]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 68 (clash_small hn l)))
  apply ticket_bound (R := R) hn hl (hu.trans (lane n).right) (callsAt R U V) _ he hv
  intro x hx
  obtain ⟨ht,hx'⟩ := mem_shell.mp (hy x hx)
  obtain ⟨i,hi⟩ := (R.store_mem _).mp hx'
  exact ⟨ht.2, i, hi, far_ticket ha hu hi (he _ hx) (hv _ hx)⟩


lemma rate_light {Ω : Type} [Fintype Ω] {b₀ B : ℝ} (hb : 1 ≤ b₀) (hB : 0 < B)
    (hd : Scale (lane l) (K l) B) (hc : 64*B ≤ (2:ℝ)^(lane l).bump)
    {f : Ω → Finset (Word (lane l).width)}
    (h : ∀ W ∈ office l, ∀ t, Light (fun i => (mixed W (f i) t : ℝ)) b₀
      (B*demand (lane l).width W)) :
    Foresight.LightStep (rate K) (32*b₀) l
      (fun w : Dice Ω l (K l) => Splice.print (lane l) f w) := by
  intro n t
  by_cases hn : crossing l n
  · have hh₀ := hn
    obtain ⟨he,hl,ha,hu⟩ := hh₀
    have hh := pivot_good ha
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hh).1
    have hw := probe_bound hl h₁ h₂ (mem_filter.mp hh).2
    have ht := he.old_tilt ha.le (hu.trans (lane n).right) hl
    simp only [rate,ite_eq_left hn,callsAt]
    exact stress_bound hd hB hc hb hw (h _ (probe_in hh)) ht (sqrt_nonneg _) _ _
  · simp only [rate,ite_eq_right hn,Nat.cast_zero,mul_zero,zero_div,exp_zero]
    rw [expect_eq_sum_div_card,sum_const,nsmul_eq_mul,mul_one]
    by_cases h : ((univ : Finset (Dice Ω l (K l))).card : ℝ) = 0
    · rw [h,zero_div];norm_num
    rw [div_self h];norm_num

end Erdos749.Jetty
