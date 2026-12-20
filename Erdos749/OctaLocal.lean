import Erdos749.OctaDraw

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Octa

/-! The restriction of the signed functional to degree-four marked
hit polynomials is a genuine probability law. Products with the free
diagonal or unused vertices are also allowed up to vertex degree seven. -/

open Exposure

variable {a : Coin} {n N : ℕ} {v : Draw V} {U T : V}

def Allowed (n N : ℕ) (W : V) :=
  ∃ U ⊆ slots n, ∃ T ⊆ free n N, W = combine n (U,U) T ∧
    (2*U.card+T.card ≤ 7 ∨ U.card = 4 ∧ T = ∅)

def MarkedPoly (n N : ℕ) (f : M) :=
  ∃ c : M, ∀ F ⊆ range N,
    f F = ∑ W ∈ (range N).powerset with Allowed n N W, c W * Marked.test W F

def restore (a : Coin) (n N : ℕ) (v : Draw V) :=
  v.bind fun H => (Draw.coin a (free n N)).map (combine n (H,H))

lemma Mask.cap (h : Mask a n v) (hn : n < N) : (restore a n N v).On (Budget 9 n N) := by
  refine h.1.bind fun H hH => (Draw.on_coin _ _).map fun F hF =>
    ⟨combine_sub hn hH.1 hH.1 hF,?_⟩
  rw [ordered,count,combine_hits hH.1 hH.1 hF,inter_self]
  unfold Moment.diag
  split_ifs <;> omega

lemma Mask.missed (h : Mask a n v) (N) : (restore a n N v).E (Exposure.miss n) ≤ v.E vacant := by
  rw [restore,Draw.bind_E]
  apply h.1.mono
  intro H hH
  let D := Draw.coin a (free n N)
  rw [Draw.map_E,← D.const (vacant H)]
  apply (Draw.on_coin a (free n N)).mono
  intro F hF
  simp only [Exposure.miss,ordered,count,combine_hits hH.1 hH.1 hF,inter_self,vacant,← card_eq_zero]
  split_ifs <;> norm_num
  omega

lemma Mask.local_query (h : Mask a n v) (hu : U ⊆ slots n) (ht : T ⊆ free n N) :
    (restore a n N v).E (Marked.test (combine n (U,U) T)) =
      factor U.card * wt a (combine n (U,U) T) := by
  let D := Draw.coin a (free n N)
  rw [restore,Draw.bind_E]
  calc
    _ = v.E (fun H => Marked.test U H * D.E (query T)) := by
      apply h.1.congr
      intro H hh
      rw [Draw.map_E,← Draw.scale]
      apply (Draw.on_coin a (free n N)).congr
      intro F hf
      change query _ _ = query U H * _
      rw [combine_query hu hu ht hh.1 hh.1 hf]
      simp only [pairQ,query]
      split_ifs <;> norm_num
    _ = _ := by
      rw [v.scale_r,h.2 _ hu,coin_match T.card a (free n N) _ ht le_rfl,wt,
        combine_product hu hu ht,Marked.entry]
      simp only [Coin.prob,prod_mul_distrib]
      ring

lemma Mask.agrees (h : Mask a n v) {W : V} (hw : Allowed n N W) :
    (restore a n N v).E (Marked.test W) = kernel a W := by
  obtain ⟨U,hu,T,ht,rfl,hc⟩ := hw
  rw [h.local_query hu ht,kernel]
  rcases hc with hc|⟨hc,rfl⟩
  · have hh : ¬ Balanced (combine n (U,U) T) := by
      intro hb
      have hh := hb.card
      rw [combine_card hu hu ht] at hh
      omega
    simp [hh,factor,show U.card ≤ 3 by omega]
  · have hh : Balanced (combine n (U,U) ∅) := ⟨n,U,hu,hc,by simp [combine,ends]⟩
    rw [ite_eq_left hh,hc]
    norm_num [factor]
    ring

lemma Mask.polynomial (h : Mask a n v) (hn : n < N) {f : M} (hf : MarkedPoly n N f) :
    E a (range N) f = (restore a n N v).E f := by
  obtain ⟨c,hc⟩ := hf
  have he : (restore a n N v).On (· ⊆ range N) :=
    (h.cap hn).weaken fun _ h => h.1
  let A := (range N).powerset.filter (Allowed n N)
  have ht (F) (hF : F ⊆ range N) : f F = (∑ W ∈ A, c W • Marked.test W) F := by
    rw [hc _ hF,Finset.sum_apply]
    rfl
  rw [cong a ht,he.congr ht,map_sum,map_sum]
  refine sum_congr rfl fun W hw => ?_
  obtain ⟨hs,hu⟩ := mem_filter.mp hw
  rw [map_smul,map_smul,h.agrees hu,read _ (mem_powerset.mp hs)]

end Erdos749.Moment.Octa
