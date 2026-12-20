import Erdos749.WideHoles

open Finset Real Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Packed
open scoped Classical Topology
noncomputable section
namespace Erdos749.Wide

open Erdos749.FiniteTest

/-! Multiplication by the initial all-ones word computes every prefix.
Use a lane-wise bias for a rational comparison, not a floating estimate. -/

variable {F : Finset ℕ} {a b k n N C w : ℕ}

lemma initial (F : Finset ℕ) (hn : n < N) :
    ways F (range N) n = (F ∩ range (n+1)).card := by
  apply card_bij' (fun p _ => p.1) (fun i _ => (i,n-i))
  · intro p hp
    obtain ⟨⟨hf,_⟩,he⟩ := mem_solutions.mp hp
    exact mem_inter.mpr ⟨hf,mem_range.mpr (by omega)⟩
  · intro i hi
    obtain ⟨hf,hi⟩ := mem_inter.mp hi
    have := mem_range.mp hi
    exact mem_solutions.mpr ⟨⟨hf,mem_range.mpr (by dsimp; omega)⟩,by dsimp; omega⟩
  · intro p hp
    have := (mem_solutions.mp hp).2
    exact Prod.ext rfl (by dsimp; omega)
  · intro _ _; rfl

lemma seen (hn : n < N) : ways (range N) (range N) n = n+1 := by
  rw [initial _ hn,inter_eq_right.mpr (range_mono hn),card_range]

lemma missed (F : Finset ℕ) (hn : n < N) :
    ways (holes F N) (range N) n = (holes F (n+1)).card := by
  rw [initial _ hn]
  congr 1
  ext i
  simp only [holes,mem_inter,Finset.mem_sdiff,mem_range]
  grind

def budget (w N a b : ℕ) (xs : List ℕ) : Prop :=
  (top w (2*N) + b * (spread w N * spread w N)
    - a * (gaps w N xs * spread w N)) &&& top w N = top w N

lemma prefix_bound {xs : List ℕ} (hd : xs.Nodup) (hF : xs.toFinset ⊆ range N)
    (hN : N ≤ 2^w) (ha : a*N ≤ 2^w) (hb : b*N < 2^w)
    (hc : budget w N a b xs) (hn : n < N) :
    a * (holes xs.toFinset (n+1)).card ≤ b*(n+1) := by
  let G := holes xs.toFinset N
  have hg : G ⊆ range N := sdiff_subset
  have hp (i : ℕ) : b*ways (range N) (range N) i < 2^w :=
    (Nat.mul_le_mul_left b ((ways_card_left _ _ _).trans (card_range _).le)).trans_lt hb
  have hq (i : ℕ) : a*ways G (range N) i ≤ 2^w :=
    (Nat.mul_le_mul_left a ((ways_card_left _ _ _).trans
      ((card_le_card hg).trans (card_range _).le))).trans ha
  have he (i : ℕ) (_ : i < 2*N) :
      a*ways G (range N) i ≤ 2^w+b*ways (range N) (range N) i :=
    (hq i).trans (Nat.le_add_right _ _)
  have hl (i : ℕ) (_ : i < 2*N) :
      2^w+b*ways (range N) (range N) i-a*ways G (range N) i < lane w := by
    have := hp i
    rw [lane,pow_succ]
    omega
  have hs : spread w N = mon w (range N) := spread_eq _ _
  rw [budget,gap_eq hd hF hN,hs,conv hg (Subset.refl _),conv (Subset.refl _) (Subset.refl _),
    top,flat,scale,scale,add,sub he] at hc
  have ht := light hl (by omega) hc hn
  change 2^w ≤ 2^w+b*ways (range N) (range N) n-a*ways (holes xs.toFinset N) (range N) n at ht
  rw [seen hn,missed _ hn] at ht
  have : 0 < (2:ℕ)^w := by positivity
  omega

/-- All prefix misses bounded by the rational fraction b/a. -/
def Rate (C N a b : ℕ) : Prop :=
  ∃ F ⊆ range N, ∀ n < N, ways F F n ≤ C ∧ a*(holes F (n+1)).card ≤ b*(n+1)

theorem certify_rate {xs : List ℕ} {s : ℕ} (hs : s ≤ 4095)
    (hw : N ≤ 2^w ∧ a*N ≤ 2^w ∧ b*N < 2^w)
    (hx : shape anyPoint xs s N = true) (hc : capped N N C xs) (hd : budget w N a b xs) :
    Rate C N a b := by
  obtain ⟨hn,hF,hcard⟩ := ordered hx
  exact ⟨_,hF,fun _ hi => ⟨upper hn hF (hcard.trans_le hs) (by omega) hc hi,
    prefix_bound hn hF hw.1 hw.2.1 hw.2.2 hd hi⟩⟩

lemma Rate.test {M D : ℕ} (h : Rate C N a b) (ha : 0 < a) (hk : k*b ≤ a)
    (hM : M ≤ N) (hC : C ≤ D) : FiniteTest.test k D M := by
  obtain ⟨F,_,hF⟩ := h
  refine ⟨_,mem_powerset.mpr (box_range ↑F M),?_⟩
  intro i hi
  have hi := mem_range.mp hi
  obtain ⟨hr,hh⟩ := hF i (hi.trans_le hM)
  obtain ⟨h₁,h₂⟩ := clipped (↑F) hi
  obtain ⟨h₃,h₄⟩ := @signals F ↑F i (fun _ _ => Iff.rfl)
  rw [h₁,h₂,← h₃,← h₄]
  refine ⟨hr.trans hC, Nat.le_of_mul_le_mul_left ?_ ha⟩
  calc
    _ = k * (a * (holes F (i+1)).card) := by ring
    _ ≤ k * (b * (i+1)) := Nat.mul_le_mul_left _ hh
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hk

end Erdos749.Wide
