import Erdos749.CrownReplay

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Crown

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


variable {d : ℕ}

lemma like (a : Coin) (hr : 8 ≤ R) (L) : Quint.Like a L (law a R τ (range L)) := by
  refine ⟨fun h => domain a (fun F hF _ => h F hF),fun {T} ht => ?_⟩
  rw [law_eval,patch_small a _ (show T.card < 12 by omega),mul_zero,add_zero,
    (Mosaic.like a hr L).small ht]

lemma higher {P : M} (h : Exposure.Polynomial d L P) (hd : d ≤ k) :
    Exposure.Polynomial k L P := by
  obtain ⟨w,hw⟩ := h
  refine ⟨fun X => if X.card ≤ d then w X else 0,fun F hF => ?_⟩
  rw [hw F hF]
  simp only [ite_mul,zero_mul,← sum_filter,filter_filter]
  congr 1
  ext X
  simp only [mem_filter]
  grind

lemma Reserve.quint (h : Reserve a L R δ σ ρ K Ω τ) (hr : 8 ≤ R)
    {f : M} (hf : Quint.Cone L f) : 0 ≤ law a R τ (range L) f := by
  have ha := h.frame.stock.toControl
  induction hf with
  | old hh => exact ((like a hr L).shield ha).positive hh
  | square hh => exact square_six h (higher hh (by decide))
  | @localTest n P q hn hf hh =>
    rw [map_add,(like a hr L).inherit_marked hf,
      ← (Quint.like a L).inherit_marked hf,event,Mosaic.same_event a hr,← map_add]
    exact (ha.level L).positive (.localTest q hn hf hh)
  | add _ _ h₁ h₂ => rw [map_add]; exact add_nonneg h₁ h₂
  | scale hh _ ih => rw [map_smul,smul_eq_mul]; exact mul_nonneg hh ih

theorem Overlay.level (ha : Overlay a s R δ σ τ) (hr : 10 ≤ R) (hd : d+17*s ≤ R)
    (h : Reserve a L R δ σ ρ K Ω τ) :
    Mosaic.Level s d L (Shield.slack a δ) (law a R τ (range L)) := by
  have hc : 8 ≤ R := by omega
  refine ⟨(like a hc L).shield ha.toControl,h.quint hc,
    fun hg => domain a (fun F hF hs => hg F ⟨hF,hs⟩),
    ?_,fun T ht hs B hb hg => ha.joint ht hs hb (by omega)⟩
  intro n hn
  rw [same_miss,Mosaic.same_hole a hc]
  exact (ha.toControl.level L).hole hn

end Erdos749.Moment.Crown
