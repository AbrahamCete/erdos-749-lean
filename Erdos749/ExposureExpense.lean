import Erdos749.ExposureGrid
import Erdos749.ExposureChernoff

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

variable {d : ℕ} {e : ℝ} {S : Bits} {b : Coin} {f : Bits → ℝ}

def Interps (h : Width e) (b : Coin) (S : Bits) (d : ℕ) (f : Bits → ℝ) :=
  ∀ hi : Bool, ∀ F : Bits, f F = ∑ i : Fin (d+1), weight e i *
    (channel hi b (node e i) (node_good h i) F).E S f

def expense (d : ℕ) (hi : Bool) (e m : ℝ) :=
  ∑ i : Fin (d+1), |weight e i| * exp (-(gain hi (node e i) e * m))

lemma expense_zero (d : ℕ) (hi : Bool) (h : Width e) :
    Tendsto (expense d hi e) atTop (𝓝 0) := by
  have he (i : Fin (d+1)) : 0 < gain hi (node e i) e :=
    gain_pos hi h.small (node_pos h i) (node_lt h i)
  have ht (i : Fin (d+1)) : Tendsto (fun m => |weight e i| *
      exp (-(gain hi (node e i) e * m))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def,id_eq] using
      (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (he i)))).const_mul |weight e i|
  unfold expense
  simpa only [sum_const_zero] using tendsto_finsetSum univ fun i _ => ht i

lemma bill (hi : Bool) {h : Width e} (hf : Interps h b S d f) :
    b.E S (tail hi e (mass b S) f) ≤ expense d hi e (mass b S) * b.E S (fun F => |f F|) := by
  let g (i : Fin (d+1)) (F : Bits) := if far hi e (mass b S) F then
    |(channel hi b (node e i) (node_good h i) F).E S f| else 0
  have hp (F) : tail hi e (mass b S) f F ≤ ∑ i : Fin (d+1), |weight e i| * g i F := by
    unfold tail g
    split_ifs with he
    · rw [hf hi F]
      exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun _ _ => abs_mul _ _)
    · simp
  refine (b.mono S hp).trans ?_
  rw [Coin.sum,expense,Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [Coin.scale,mul_assoc]
  exact mul_le_mul_of_nonneg_left (charged hi b S e (node_good h i) (node_one h i) f)
    (abs_nonneg _)

def near (e u : ℝ) (F : Bits) := |(F.card:ℝ)-u| ≤ e*u

lemma dual {h : Width e} (hf : Interps h b S d f)
    (he : expense d false e (mass b S) + expense d true e (mass b S) ≤ 1/2)
    (hp : ∀ F ⊆ S, near e (mass b S) F → 0 ≤ f F) : 0 ≤ b.E S f := by
  let u := mass b S
  let l := tail false e u f
  let r := tail true e u f
  have hh (F) (hF : F ⊆ S) : |f F| ≤ f F + 2*(l F + r F) := by
    have hl := le_abs_self (f F)
    have hr := neg_le_abs (f F)
    have hu : near e u F ↔ (¬far false e u F ∧ ¬far true e u F) := by
      simp only [near,abs_le,far,level,ite_true,Bool.false_eq_true,ite_false,not_lt]
      constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    unfold l r tail
    split_ifs with h1 h2
    · linarith
    · linarith
    · linarith
    · rw [abs_of_nonneg (hp F hF (hu.mpr (by constructor <;> assumption)))]
      linarith
  have hc : b.E S (fun F => |f F|) ≤ b.E S f + 2*(b.E S l + b.E S r) := by
    rw [← Coin.add,← Coin.scale,← Coin.add]
    exact (Draw.on_coin b S).mono hh
  have ha := b.nonneg (S := S) (fun F => abs_nonneg (f F))
  have hm := mul_le_mul_of_nonneg_right he ha
  unfold l r u at hc
  linarith only [bill false hf,bill true hf,hc,hm]

end Erdos749.Moment.Exposure
