import Erdos749.FjordPrune

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-! From the dyadic ledger to all prefixes. The logarithm is natural
unless its base is explicitly supplied. -/

variable {A : Set ℕ}
open scoped Pointwise

def Sparse (A : Set ℕ) : Prop :=
  ∀ m : ℕ, (gaps A (2^m)).card * 2^(m.sqrt+1) ≤ 5*2^m

def Capped (A : Set ℕ) (K : ℕ) : Prop :=
  ∀ m t : ℕ, t < 4^(2^m) → sumRep A t ≤ fuel K m

lemma Sparse.all (h : Sparse A) (hn : 0 < n) :
    (gaps A n).card * 2^(height (band n+1)) ≤ 10*n := by
  have he : gaps A n ⊆ gaps A (2^(band n+1)) :=
    filter_subset_filter _ (range_mono (band_upper n).le)
  refine (Nat.mul_le_mul_right _ (card_le_card he)).trans ((h _).trans ?_)
  rw [pow_succ]
  have := band_lower hn.ne'
  omega

lemma Sparse.null (h : Sparse A) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, k*(gaps A n).card ≤ n := by
  filter_upwards [eventually_ge_atTop (2^(10*k*(10*k)))] with n hn
  have hn' := lt_of_lt_of_le (by positivity : 0 < 2^(10*k*(10*k))) hn
  have hh : 10*k ≤ height (band n+1) := by
    have hu : 10*k ≤ Nat.sqrt (band n+1) :=
      Nat.le_sqrt.mpr (le_trans (Nat.le_log_of_pow_le (by decide) hn) (Nat.le_succ _))
    exact hu.trans (Nat.le_succ _)
  have he := (Nat.mul_le_mul_left (gaps A n).card (hh.trans Nat.lt_two_pow_self.le)).trans
    (h.all hn')
  rw [mul_comm, mul_assoc] at he
  omega

lemma log4_low (hN : 0 < N) : (Nat.log 4 N:ℝ) ≤ log N := by
  have hl := log_le_log (by positivity : 0 < (4:ℝ)^Nat.log 4 N)
    (by exact_mod_cast Nat.pow_log_le_self 4 hN.ne' : (4:ℝ)^Nat.log 4 N ≤ N)
  rw [log_pow] at hl
  have h₄ : 1 ≤ log 4 := (le_log_iff_exp_le (by norm_num)).mpr
    (by linarith [exp_one_lt_three])
  exact (le_mul_of_one_le_right (by positivity) h₄).trans hl

lemma log_grows {b : ℕ} (hb : 1 < b) : Tendsto (Nat.log b) atTop atTop := by
  apply tendsto_atTop.mpr
  intro k
  filter_upwards [eventually_ge_atTop (b^k)] with x hx using Nat.le_log_of_pow_le hb hx

lemma fuel_small (K d : ℕ) : ∀ᶠ m : ℕ in atTop, (fuel K (m+1))^d ≤ 2^m := by
  let L := K*d
  filter_upwards [eventually_ge_atTop ((2*L+2)*(2*L+2))] with m hm
  have hh : 2*L+2 ≤ Nat.sqrt (m+1) := Nat.le_sqrt.mpr (by omega)
  rw [fuel,← pow_mul,mul_right_comm]
  apply Nat.pow_le_pow_right (by decide)
  change L*(Nat.sqrt (m+1)+1) ≤ m
  have hr := Nat.sqrt_le (m+1)
  nlinarith

lemma Capped.subpower (h : Capped A K) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ t ≤ N, (sumRep A t : ℝ)^d ≤ log N := by
  have hg := (log_grows (by decide : 1 < 2)).comp (log_grows (by decide : 1 < 4))
  filter_upwards [hg.eventually (fuel_small K d),eventually_ge_atTop 4] with N hN h₄
  have hn : 1 ≤ Nat.log 4 N := Nat.le_log_of_pow_le (by decide) h₄
  have h₀ : 0 < N := by omega
  have hu : N < 4^(2^(band (Nat.log 4 N)+1)) :=
    (Nat.lt_pow_succ_log_self (by decide : 1 < 4) N).trans_le
      (Nat.pow_le_pow_right (by decide) (band_upper _))
  intro t ht
  apply le_trans _ (log4_low h₀)
  exact_mod_cast (Nat.pow_le_pow_left (h _ _ (ht.trans_lt hu)) d).trans
    (le_trans hN (band_lower (show Nat.log 4 N ≠ 0 by omega)))

lemma Sparse.end_block (h : Sparse A) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ i < n, n ≤ i+1+(gaps A n).card ∧
      k*(gaps A n).card ≤ n ∧ ∀ t ∈ shell i, t ∈ A+A := by
  filter_upwards [h.null 2,h.null k,eventually_gt_atTop 0] with n hn hk hp
  let s := gaps A n
  have hs : s.card < n := by unfold s; omega
  have he : ¬ Ico (n-(s.card+1)) n ⊆ s := by
    intro he
    have hc := card_le_card he
    rw [Nat.card_Ico] at hc
    omega
  obtain ⟨i,hi,hg⟩ := not_subset.mp he
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  refine ⟨i,hu,by change n ≤ i+1+s.card; omega,hk,fun t ht => ?_⟩
  exact by_contra (fun he => hg (mem_filter.mpr ⟨mem_range.mpr hu,t,ht,he⟩))

lemma shell_volume (hi : 4^(i+1) ≤ N) (hc : ∀ t ∈ shell i, t ∈ A+A) :
    2^i ≤ (box A N).card := by
  let X := box A N
  have he : shell i ⊆ (X ×ˢ X).image (fun z => z.1+z.2) := by
    intro t ht
    obtain ⟨x,hx,y,hy,rfl⟩ := Set.mem_add.mp (hc t ht)
    have hu := (mem_Ico.mp ht).2.trans_le hi
    exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨mem_box.mpr ⟨by dsimp only; omega,hx⟩,
      mem_box.mpr ⟨by dsimp only; omega,hy⟩⟩,rfl⟩
  have hh := (card_le_card he).trans card_image_le
  rw [card_product,← sq,shell,Nat.card_Ico,pow_succ] at hh
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [← pow_mul,mul_comm i,pow_mul,show (2:ℕ)^2=4 by rfl]
  exact le_trans (by omega : 4^i ≤ 4^i*4-4^i) hh

/-- An all-prefix conclusion, not a subsequence conclusion. -/
lemma Sparse.growth (h : Sparse A) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, N^d ≤ (box A N).card^(2*d+1) := by
  have hg := log_grows (by decide : 1 < 4)
  filter_upwards [hg.eventually (h.end_block (4*d+2)),
    hg.eventually (eventually_ge_atTop (8*d+2)),eventually_gt_atTop 0] with N hN hn hp
  obtain ⟨i,hi,hl,hk,hc⟩ := hN
  have hv := shell_volume ((Nat.pow_le_pow_right (by decide : 0 < 4) hi).trans
    (Nat.pow_log_le_self _ hp.ne')) hc
  calc
    _ ≤ (4^(Nat.log 4 N+1))^d :=
      Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 4) _).le _
    _ ≤ (2^i)^(2*d+1) := by
      rw [show (4:ℕ)=2^2 by rfl,← pow_mul,← pow_mul,← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      change 2*((Nat.log 4 N+1)*d) ≤ i*(2*d+1)
      nlinarith only [hn,hk,Nat.mul_le_mul_right (2*d+1) hl]
    _ ≤ _ := Nat.pow_le_pow_left hv _

end Erdos749.Fjord
