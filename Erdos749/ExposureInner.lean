import Erdos749.ExposurePair
import Erdos749.ExposureConcentrate

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Exposure

/-! Condition on both sample sizes, then resample the intersection
size. One of the two sides of any degree-(2k+1) monomial has at most
k vertices. This is where the factor of two is recovered. -/

variable {S : Bits} {j d k g : ℕ} {p : ℝ} {e z : ℝ}

def flat (p : ℝ) (hp : p ∈ Set.Icc (0:ℝ) 1) : Coin :=
  ⟨fun _ => p,fun _ => hp.1,fun _ => hp.2⟩

lemma flat_mass (p hp S) : mass (flat p hp) S = S.card * p := by
  simp [mass,flat]

lemma share_avg {hp : p ∈ Set.Icc (0:ℝ) 1} {v : Draw Bits}
    (ho : v.On (· ⊆ S)) (hm : matchD d (flat p hp) S v) (hs : j ≤ S.card) (hj : j ≤ d) :
    v.E (fun F => share S.card F.card j) = p^j := by
  have hh (A) (ha : A ∈ powersetCard j S) : v.E (query A) = p^j := by
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp ha
    rw [hm _ hu (hc.trans_le hj)]
    simp [hc,flat]
  have hc : v.E (fun F => fall j F.card) = fall j S.card * p^j := by
    have he := ho.congr (f := fun F => fall j F.card)
      (g := fun F => (j.factorial:ℝ)*∑ A ∈ powersetCard j S, query A F)
      (fun _ h => Marked.fall_eq h j)
    rw [he,v.scale,v.sum_E,sum_congr rfl hh,sum_const,nsmul_eq_mul,C_card,fall_C,mul_assoc]
  have hf : 0 < fall j S.card := by
    unfold fall
    exact_mod_cast Nat.descFactorial_pos.mpr hs
  unfold share
  simp only [div_eq_mul_inv]
  rw [v.scale_r,hc]
  field_simp

def inside (g k : ℕ) (z : ℝ) (S : Bits) (p : ℝ) (v : Draw Pair) :=
  Guard S g z v ∧ ∀ A ⊆ S, ∀ B ⊆ S, A.card+B.card ≤ 2*k+1 →
    v.E (pairQ A B) = p^A.card * p^B.card

lemma inner (S : Bits) (hp : p ∈ Set.Icc (0:ℝ) 1)
    (v : Draw Bits) (ho : v.On (fun F => F ⊆ S ∧ near e (S.card*p) F))
    (hm : matchD (2*k+1) (flat p hp) S v)
    (hc : ∀ F G, near e (S.card*p) F → near e (S.card*p) G →
      ∃ z' ≤ z, ∃ q, Counts k g S.card F.card G.card z' q) :
    ∃ w, inside g k z S p w := by
  have hex (F G) : ∃ w : Draw Pair, near e (S.card*p) F → near e (S.card*p) G →
      Guard S g z w ∧ ∀ A ⊆ S, ∀ B ⊆ S, A.card+B.card ≤ 2*k+1 →
        w.E (pairQ A B) = share S.card F.card A.card * share S.card G.card B.card := by
    by_cases h : near e (S.card*p) F ∧ near e (S.card*p) G
    · obtain ⟨z',hz,q,hq⟩ := hc F G h.1 h.2
      obtain ⟨w,hw⟩ := hq.law
      exact ⟨w,fun _ _ => ⟨⟨hw.1.1,hw.1.2.trans hz⟩,hw.2⟩⟩
    exact ⟨Draw.point (∅,∅),fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim⟩
  choose w hw using hex
  refine ⟨v.bind (fun F => v.bind (w F)),
    Guard.bind ho (fun F hF => Guard.bind ho fun G hG => (hw _ _ hF.2 hG.2).1),?_⟩
  intro A hA B hB hd
  have hz : v.On (· ⊆ S) := ho.weaken fun _ h => h.1
  rw [Draw.bind_E]
  calc
    _ = v.E fun F => v.E fun G => share S.card F.card A.card * share S.card G.card B.card := by
      exact ho.congr fun F hF => ho.congr fun G hG => (hw F G hF.2 hG.2).2 _ hA _ hB hd
    _ = _ := by
      simp_rw [v.scale (share _ _ _),share_avg hz hm (card_le_card hB) (by omega)]
      rw [v.scale_r,share_avg hz hm (card_le_card hA) (by omega)]

end Erdos749.Moment.Exposure
