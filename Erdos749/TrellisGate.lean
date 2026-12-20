import Erdos749.TrellisSelector

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis


open scoped BigOperators
variable {Ω ι : Type} [Fintype Ω] {X : Ω → ℝ} {q b u z : ℝ} {p : ℕ}

def Gate (q b u z : ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ (exp t-1) * u + 20002 * b * log q ≤ t*z

lemma Gate.weaken {a c : ℝ} (h : Gate q b u z) (ha : a ≤ u) (hc : z ≤ c) :
    Gate q b a c := by
  obtain ⟨t, ht, hg⟩ := h
  refine ⟨t,ht,le_trans ?_ (hg.trans (mul_le_mul_of_nonneg_left hc ht.le))⟩
  exact add_le_add_left (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr (one_le_exp_iff.mpr ht.le))) _

lemma Gate.safe (h : Gate q b u z) (hq : 0 < q) (hb : 0 < b) (hx : Light X b u) :
    Safe (fun w => X w ≤ z) (1/q^20002) := by
  obtain ⟨t, ht, hg⟩ := h
  apply (hx.tail hb ht.le z).weaken
  have hh : exp (-((↑(20002 : ℕ) : ℝ) * log q)) = 1/q^20002 := by
    rw [exp_neg, exp_nat_mul, exp_log hq, one_div]
  rw [← hh, exp_le_exp, div_le_iff₀ hb, Nat.cast_ofNat]
  linarith

lemma log_large (h : 9 ≤ q) : 1 < log q :=
  (lt_log_iff_exp_lt (by linarith)).mpr (by linarith [exp_one_lt_three])

lemma Gate.rare (hq : 9 ≤ q) :
    Gate q b (6*(1/q)) (6+20002*b) := by
  have hh := log_large hq
  have hp : 0 < q := by linarith
  refine ⟨log q, by linarith, ?_⟩
  rw [exp_log hp]
  have h : (q-1)*(6*(1/q)) ≤ 6 := by field_simp; linarith
  linarith

lemma Gate.ordinary (hq : 9 ≤ q) :
    Gate q b 6 ((6+20002*b)*log q/log (log q)) := by
  have hh := log_large hq
  have hp : 0 < log q := by linarith
  have ht := log_pos hh
  refine ⟨log (log q), ht, ?_⟩
  rw [exp_log hp, mul_div_cancel₀ _ ht.ne']
  linarith

lemma Gate.large (hu : 0 ≤ u) :
    Gate q b u (2*u + 20002*b*log q) := by
  refine ⟨1,by norm_num,?_⟩
  nlinarith [exp_one_lt_three]

theorem together [Nonempty Ω] (hp : 9 ≤ p) (hb : 0 < b) (L : Finset ι)
    (hL : L.card ≤ p^20001) (F : ι → Ω → ℝ) (m r : ι → ℝ)
    (hf : ∀ i ∈ L, Light (F i) b (m i))
    (hr : ∀ i ∈ L, Gate p b (m i) (r i)) :
    ∃ w, ∀ i ∈ L, F i w ≤ r i := by
  have hp' : (9 : ℝ) ≤ p := by exact_mod_cast hp
  have hh := safe_family (le_trans (by decide : 1 ≤ 9) hp) L hL
    (fun i w => F i w ≤ r i)
    (fun i hi => (hr i hi).safe (by linarith) hb (hf i hi))
  exact hh.choose (by rw [div_lt_iff₀ (by linarith)]; linarith)

end Erdos749.Trellis
