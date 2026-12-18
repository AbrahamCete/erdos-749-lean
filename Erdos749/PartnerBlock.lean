import Erdos749.PartnerGrow

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Partner

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {W : Finset (Set ℕ)}
variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair}

/-! The previous block has no self-sum on the new band. For mixed
sums the host extends to infinity, so one must carry a potential. -/

structure done (W : Finset (Set ℕ)) (F : Finset ℕ) (g k z r L : ℕ) : Prop
    extends valid W F g k where
  loc : F ⊆ range (2*L^2)
  small : F.card ≤ 2*r
  many : r ≤ F.card
  cost : ∀ D ∈ W, ∀ T, (∑ n ∈ T, wealth D F z n) ≤ 2*r*z^(k+1)

lemma start (h : room p (W.card*c) (W.card*d) g k y z r L) (hd : ∀ D ∈ W, economy D p d)
    (hs : ∀ D ∈ W, sparse D c) (hr : 0 < r) (hz : 0 < z)
    (hf : valid W F g k) (hl : ∀ x ∈ F, 2*x < L^2) (hm : F.card ≤ r)
    (hw : ∀ D ∈ W, ∀ T, (∑ n ∈ T, wealth D F z n) ≤ r*z^(k+1)) :
    ∃ G : Finset ℕ, F ⊆ G ∧ (∀ x ∈ G, x < L^2 → x ∈ F) ∧ done W G g k z r L := by
  have ht : growing W F g k y z r L 0 := by
    refine ⟨hf,fun _ hx => mem_range.mpr (by have := hl _ hx; omega),by simpa,?_,hw⟩
    have hh (n : ℕ) (hn : n ∈ band L) : power F y n = 1 := by
      have hh := (mem_Ico.mp hn).1
      have he : ways F F n = 0 := ways_zero (fun a ha b hb => by
        have := hl a ha
        have := hl b hb
        omega)
      simp [power,count,he]
    rw [sum_congr rfl hh,sum_const,smul_eq_mul,band,Nat.card_Ico]
    omega
  obtain ⟨G,hu,h₀,hc,hG⟩ := growing.more h hd hs hr hz ht (le_refl r)
  refine ⟨G,hu,h₀,hG.tovalid,hG.loc,by omega,by omega,?_⟩
  intro D hD T
  simpa only [two_mul] using hG.cost D hD T

lemma initial (h : room p (W.card*c) (W.card*d) g k y z r L) (hd : ∀ D ∈ W, economy D p d)
    (hs : ∀ D ∈ W, sparse D c) (hr : 0 < r) (hz : 0 < z) :
    ∃ G : Finset ℕ, done W G g k z r L := by
  have he : valid W ∅ g k := by
    constructor <;> simp [count,ways,solutions,level]
  obtain ⟨G,_,_,hG⟩ := start h hd hs hr hz he (by simp) (by simp)
    (by simp [wealth,weight,level])
  exact ⟨G,hG⟩

lemma advance (h : room p (W.card*c) (W.card*d) g k y (2*z) s M) (hd : ∀ D ∈ W, economy D p d)
    (hs : ∀ D ∈ W, sparse D c) (hz : 0 < z) (hu : 0 < s) (hr : 2*r ≤ s) (hl : 2*L ≤ M)
    (hf : done W F g k z r L) :
    ∃ G : Finset ℕ, F ⊆ G ∧ (∀ x ∈ G, x < M^2 → x ∈ F) ∧ done W G g k (2*z) s M := by
  refine start h hd hs hu (by positivity) hf.tovalid ?_ (hf.small.trans hr) ?_
  · intro x hx
    have := mem_range.mp (hf.loc hx)
    nlinarith only [this,Nat.pow_le_pow_left hl 2]
  · intro D hD T
    have hh (n) : wealth D F (2*z) n ≤ 2^k * wealth D F z n :=
      (scale z (level D F n)).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
        (by decide : 0 < 2) (hf.mixed D hD n)))
    refine (sum_le_sum (s := T) (fun n _ => hh n)).trans ?_
    rw [← Finset.mul_sum,mul_pow,pow_succ 2 k]
    refine (Nat.mul_le_mul_left _ (hf.cost D hD T)).trans ?_
    nlinarith only [Nat.mul_le_mul_right (2^k*z^(k+1)) (show r ≤ s by omega)]

end Erdos749.Trap.Partner
