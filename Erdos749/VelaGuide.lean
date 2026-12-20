import Erdos749.VelaAtom

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Vela

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

  {μ β : ℝ}
  {w : Draw}

lemma PSD.mark {H : Matrix} (h : PSD C H) (g : M) :
    PSD C (fun X Y => g X*g Y*H X Y) := by
  intro b
  apply (h (fun X => b X*g X)).trans_eq
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma PSD.inter {H : Matrix} (h : PSD C H) (n) :
    PSD C (fun X Y => (count n (X ∩ Y):ℝ)*H X Y) := by
  let g := fun i X => if i ∈ hits n X then (1:ℝ) else 0
  have hh (X Y : V) :
      (count n (X ∩ Y):ℝ)*H X Y = ∑ i ∈ slots n, g i X * g i Y * H X Y := by
    rw [← sum_mul,count,hits,← sum_boole]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    simp only [g,hits,mem_filter,hi,mem_inter,true_and,mul_ite,mul_one,mul_zero]
    split_ifs <;> first | rfl | tauto
  intro b
  simp only [check,hh,mul_sum]
  have he := sum_nonneg (s:=slots n) (f:=fun i => check C b (fun X Y => g i X*g i Y*H X Y))
    (fun i _ => h.mark (g i) b)
  apply he.trans_eq
  unfold check
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

def away (a : Coin) (n : ℕ) (β : ℝ) : Matrix := fun X Y =>
  (a.total n-1+β+count n (X ∩ Y)) * Mosaic.weight a (X ∪ Y)

def guide (h : Band (a.total n) β) (m : ℕ) (U : V) : Matrix :=
  if n = m then ideal h U else away a n β

lemma guide_psd (h : Band (a.total n) β) (st : Stocked a N R δ σ ρ K Ω τ)
    (hm : m < L) (hs : range N ⊆ range L) (hu : U ∈ six N) :
    PSD (mini N m U) (guide h m U) := by
  unfold guide
  split
  · exact ideal_psd h _ _
  have hh := tested st hm hs hu
  have ht := (hh.scale (show 0 ≤ a.total n-1+β by linarith [h.low,h.pos])).add (hh.inter n)
  unfold away
  simpa only [add_mul] using ht

lemma range_count (hx : X.card ≤ 10) (n) : count n X ≤ 5 := by
  have hh := (no_more X n).trans hx
  rw [r,ordered] at hh
  omega

lemma bound_drift (h : Band (a.total n) β) (hx : X.card ≤ 10) :
    |drift a n β X| ≤ 8*wt a X := by
  have hh : (count n X:ℝ) ≤ 5 := by exact_mod_cast range_count hx n
  have h1 : |(count n X:ℝ)-1+β| ≤ 6 := by
    exact abs_le.mpr (by constructor <;> linarith only [hh,h.pos,h.le,Nat.cast_nonneg (α:=ℝ) (count n X)])
  have h2 := mul_le_mul h1 (weight_le a X) (Mosaic.weight_nonneg a _) (by norm_num)
  have h3 := mul_le_mul (bump_le a X n 1) h.top h.hpos.le (Mosaic.weight_nonneg a _)
  unfold drift
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg (Mosaic.weight_nonneg a _),
    abs_of_nonneg (mul_nonneg (mul_nonneg (wt_pos a X) (bumped_bounds _ _ _).1) h.hpos.le)]
  linarith only [h2,h3,weight_le a X]

lemma bound_away (h : Band (a.total n) β) (hx : X ∈ short N) (Y) :
    |away a n β X Y| ≤ 4*wt a (X ∪ Y) := by
  have h1 := (card_le_card (hits_grow (inter_subset_left : X ∩ Y ⊆ X) n)).trans (two_slots hx n)
  have hh : (count n (X ∩ Y):ℝ) ≤ 2 := by exact_mod_cast h1
  have he : |a.total n-1+β+count n (X ∩ Y)| ≤ 4 :=
    abs_le.mpr (by constructor <;> linarith only [h.low,h.top,hh,h.pos,h.le,
      Nat.cast_nonneg (α:=ℝ) (count n (X ∩ Y))])
  rw [away,abs_mul,abs_of_nonneg (Mosaic.weight_nonneg a _)]
  exact mul_le_mul he (weight_le a _) (Mosaic.weight_nonneg _ _) (by norm_num)

end Erdos749.Moment.Vela
