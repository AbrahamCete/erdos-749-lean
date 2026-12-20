import Erdos749.ShieldRefund

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa Erdos749.Moment.Prism
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Shield

/-! The restriction to marked slot monomials is genuinely positive
on ordered cap eight; this adds the diagonal dependence, not just
a bound on the number of strict slots. -/

open Exposure
variable {a : Coin} {n N : ℕ} {δ : ℝ} {w : V → Draw V} {U T : V}

def Bank (a : Coin) (n N : ℕ) (δ : ℝ) (w : V → Draw V) :=
  ∀ F, Regular a n N F →
    Flexible a n (refund a n F) (w F) ∧ (w F).E vacant ≤ slack a δ n

def draw (a : Coin) (n N : ℕ) (w : V → Draw V) :=
  (Draw.coin a (free n N)).bind fun F => (w F).map fun H => combine n (H,H) F

lemma Bank.budget (h : Bank a n N δ w) (hn : n < N) : (draw a n N w).On (Budget 8 n N) := by
  refine (regular a n N).bind fun F hf => (h F hf).1.1.map fun H hh =>
    ⟨combine_sub hn hh.1 hh.1 hf.1,?_⟩
  rw [ordered,count,combine_hits hh.1 hh.1 hf.1,inter_self,diag_read hh.1]
  by_cases hh' : Moment.diag n F = 1
  · have he := hh.2.2 (by simp [refund,D,hh'])
    omega
  have h₄ := hh.2.1
  unfold Moment.diag at hh' ⊢
  split_ifs at hh' ⊢ <;> omega

lemma Bank.cost (h : Bank a n N δ w) : (draw a n N w).E (Exposure.miss n) ≤ slack a δ n := by
  rw [draw,Draw.bind_E,← (Draw.coin a (free n N)).const (slack a δ n)]
  refine (regular a n N).mono fun F hf => le_trans ?_ (h F hf).2
  rw [Draw.map_E]
  apply (h F hf).1.1.mono
  intro H hh
  simp only [Exposure.miss,ordered,count,combine_hits hh.1 hh.1 hf.1,inter_self,vacant,
    ← card_eq_zero]
  split_ifs <;> norm_num
  omega

lemma Bank.read (h : Bank a n N δ w) (hu : U ⊆ slots n) (ht : T ⊆ free n N) :
    (draw a n N w).E (Marked.test (combine n (U,U) T)) =
    (Draw.coin a (free n N)).E (fun F => trim4 (refund a n F) U.card * query T F)
      * ∏ i ∈ U, a.prob n i := by
  let v := Draw.coin a (free n N)
  rw [draw,Draw.bind_E,← v.scale_r]
  apply (regular a n N).congr
  intro F hf
  rw [Draw.map_E]
  have hw := (h F hf).1
  calc
    _ = (w F).E (Marked.test U) * query T F := by
      rw [← Draw.scale_r]
      apply hw.1.congr
      intro H hh
      change query _ _ = query U H * _
      rw [combine_query hu hu ht hh.1 hh.1 hf.1]
      simp only [pairQ,query]
      split_ifs <;> norm_num
    _ = _ := by rw [hw.2 _ hu,Marked.entry]; ring

lemma Bank.agrees (h : Bank a n N δ w) (ha : Profile a δ) (hn : n < N)
    (hu : Allowed n N U) : (draw a n N w).E (Marked.test U) = Octa.kernel a U := by
  obtain ⟨A,hA,B,hB,rfl,hc⟩ := hu
  rw [h.read hA hB,Octa.kernel,Octa.wt,combine_product hA hA hB]
  rcases hc with hc|⟨hc,rfl⟩
  · have hh : ¬ Balanced (combine n (A,A) B) := by
      intro hb
      have hh := hb.card
      rw [combine_card hA hA hB] at hh
      omega
    have he (F) : trim4 (refund a n F) A.card = 1 := ite_eq_left (by omega)
    simp only [ite_eq_right hh,he,one_mul]
    rw [coin_match B.card a _ _ hB le_rfl]
    simp only [Coin.prob,prod_mul_distrib]
    ring
  · have hh : Balanced (combine n (A,A) ∅) := ⟨n,A,hA,hc,by simp [combine,ends]⟩
    rw [ite_eq_left hh,hc]
    have he (F) : trim4 (refund a n F) 4 * query ∅ F = refund a n F := by
      simp [trim4,query]
    simp only [he,refund_mean ha hn,prod_empty,Coin.prob,prod_mul_distrib]
    ring

theorem marked (ha : Profile a δ) (hn : n < N) :
    ∃ v, Draw.On v (Budget 8 n N) ∧ v.E (Exposure.miss n) ≤ slack a δ n ∧
      ∀ f, MarkedPoly n N f → Octa.E a (range N) f = v.E f := by
  have : Nonempty (Draw V) := ⟨Draw.point ∅⟩
  choose! w hw using (fun F (hf : Regular a n N F) => conditional ha hf)
  have h : Bank a n N δ w := hw
  refine ⟨draw a n N w,h.budget hn,h.cost,?_⟩
  rintro f ⟨c,hc⟩
  have he : (draw a n N w).On (· ⊆ range N) :=
    (h.budget hn).weaken fun _ hh => hh.1
  let A := (range N).powerset.filter (Allowed n N)
  have ht (F) (hF : F ⊆ range N) : f F = (∑ W ∈ A, c W • Marked.test W) F := by
    rw [hc _ hF,Finset.sum_apply]
    rfl
  rw [Octa.cong a ht,he.congr ht,map_sum,map_sum]
  refine sum_congr rfl fun W hW => ?_
  obtain ⟨hs,hu⟩ := mem_filter.mp hW
  rw [map_smul,map_smul,h.agrees ha hn hu,Octa.read _ (mem_powerset.mp hs)]

end Erdos749.Moment.Shield
