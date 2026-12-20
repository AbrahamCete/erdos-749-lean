import Erdos749.ExposureCombine
import Erdos749.ExposureMask

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! The exact relaxation. A separate law at each target, but one
vanishing product profile across all targets and all horizons. -/

variable {a : Coin} {n N k g d c : ℕ}

def Face (c n N : ℕ) (F : Bits) : Prop :=
  F ⊆ range N ∧ 1 ≤ sumRep (↑F : Set ℕ) n ∧ sumRep (↑F : Set ℕ) n ≤ c

def Budget (c n N : ℕ) (F : Bits) : Prop :=
  F ⊆ range N ∧ sumRep (↑F : Set ℕ) n ≤ c

def miss (n : ℕ) (F : Bits) : ℝ := if sumRep (↑F : Set ℕ) n = 0 then 1 else 0

def Soft (z : ℝ) (a : Coin) (d c : ℕ) :=
  ∀ᶠ n in atTop, ∀ N > n, ∃ v, Draw.On v (Budget c n N) ∧ v.E (miss n) ≤ z ∧
    matchD d a (range N) v

def Works (a : Coin) (d c : ℕ) :=
  ∀ᶠ n in atTop, ∀ N > n, ∃ v, Draw.On v (Face c n N) ∧ matchD d a (range N) v

def Possible (d c : ℕ) : Prop :=
  ∃ a : Coin, Tendsto a.p atTop (𝓝 0) ∧ Works a d c

lemma Soft.hard (h : Soft 0 a d c) : Works a d c := by
  filter_upwards [h] with n hn
  intro N hN
  obtain ⟨v,hv,he,hm⟩ := hn N hN
  refine ⟨v,?_,hm⟩
  let T := (range N).powerset.filter (Budget c n N)
  have ht : v.On (· ∈ T) := hv.weaken fun _ h => mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩
  intro f hf
  rw [← ht.read T]
  refine sum_nonneg fun F hF => ?_
  have h := (mem_filter.mp hF).2
  simp only [show ∀ y : Bits, @ite ℝ (y = F) (Classical.propDecidable _) 1 0 =
      (if y = F then 1 else 0) from fun y => by split_ifs <;> rfl]
  have hw : 0 ≤ v.E (fun G => if G = F then 1 else 0) := v.pos _ (by intro; split <;> norm_num)
  by_cases hh : sumRep (↑F : Set ℕ) n = 0
  · have hl : v.E (fun G => if G = F then 1 else 0) ≤ v.E (miss n) := by
      apply hv.mono
      intro G _
      by_cases hg : G = F
      · simp only [hg,miss,hh,ite_true,le_refl]
      · simp [hg,miss]; split <;> norm_num
    rw [le_antisymm (hl.trans he) hw,zero_mul]
  · exact mul_nonneg hw (hf F ⟨h.1,Nat.one_le_iff_ne_zero.mpr hh,h.2⟩)

lemma Possible.relax {d' c' : ℕ} (h : Possible d c) (hd : d' ≤ d) (hc : c ≤ c') :
    Possible d' c' := by
  obtain ⟨a,ha,hh⟩ := h
  refine ⟨a,ha,?_⟩
  filter_upwards [hh] with n hn
  intro N hN
  obtain ⟨v,hv,hm⟩ := hn N hN
  exact ⟨v,hv.weaken fun _ h => ⟨h.1,h.2.1,h.2.2.trans hc⟩,
    fun _ hu hj => hm _ hu (hj.trans hd)⟩

lemma read_vertex {z : ℝ} (hn : n < N) {w : Draw Pair}
    (hw : Exact g k z a.p (fun i => a.p (n-i)) (slots n) w) :
    ∃ v, Draw.On v (Budget (2*g+1) n N) ∧ v.E (miss n) ≤ z ∧ matchD (2*k+1) a (range N) v := by
  let D := Draw.coin a (free n N)
  have ho : D.On (· ⊆ free n N) := Draw.on_coin _ _
  refine ⟨w.bind (fun x => D.map (combine n x)),hw.1.1.bind ?_,?_,?_⟩
  · rintro ⟨X,Y⟩ ⟨hx,hy,h₂⟩
    refine ho.map fun F hf => ⟨combine_sub hn hx hy hf,?_⟩
    rw [ordered,count,combine_hits hx hy hf]
    unfold Moment.diag
    split_ifs <;> omega
  · rw [Draw.bind_E]
    refine le_trans ?_ hw.1.2
    apply hw.1.1.mono
    rintro ⟨X,Y⟩ ⟨hx,hy,_⟩
    rw [Draw.map_E,← D.const (gone _)]
    apply ho.mono
    intro F hf
    simp only [miss,ordered,count,combine_hits hx hy hf,gone]
    split_ifs <;> norm_num
    omega
  · intro U hu hc
    obtain ⟨A,hA,B,hB,F,hF,rfl⟩ := partition hu n
    rw [combine_card hA hB hF] at hc
    rw [Draw.bind_E,combine_product hA hB hF]
    calc
      _ = w.E fun x => pairQ A B x * D.E (query F) := by
        apply hw.1.1.congr
        rintro ⟨X,Y⟩ ⟨hx,hy,_⟩
        rw [Draw.map_E,← D.scale]
        exact ho.congr fun _ h => combine_query hA hB hF hx hy h
      _ = _ := by
        rw [w.scale_r,hw.2 _ hA _ hB (by omega)]
        unfold D query
        rw [Draw.coin_E,Coin.on_prob _ hF]

lemma weights {v : Draw Bits} (hv : v.On (Face c n N)) (hm : matchD d a (range N) v) :
    ∃ w : Bits → ℝ, (∀ F ∈ (range N).powerset, 0 ≤ w F) ∧
      (∀ F ∈ (range N).powerset, ¬ Face c n N F → w F = 0) ∧
      ∀ U ⊆ range N, U.card ≤ d →
        ∑ F ∈ (range N).powerset, w F * query U F = ∏ i ∈ U, a.p i := by
  let w := fun F => v.E fun G => if G = F then 1 else 0
  have hh : v.On (· ∈ (range N).powerset) := hv.weaken fun _ h => mem_powerset.mpr h.1
  refine ⟨w,fun F _ => v.pos _ (by intro; split <;> norm_num),?_,?_⟩
  · intro F _ hf
    rw [show w F = v.E (fun _ => 0) by
      exact hv.congr fun G h => ite_eq_right (show G ≠ F from fun he => hf (he ▸ h)),v.const]
  · intro U hU hcard
    refine Eq.trans ?_ ((Draw.On.read _ hh _).trans (hm U hU hcard))
    refine sum_congr rfl fun F _ => ?_
    unfold w
    congr 2
    ext G
    split_ifs <;> rfl

end Erdos749.Moment.Exposure
