import Erdos749.FjordJoin

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-! A shell calendar and its evaluation against band-dependent tests. -/

abbrev Calendar := ℕ → Finset ℕ

def Ready (H a : ℕ) (F : Calendar) : Prop := ∀ n < a, Tile H n (F n)

def past (F : Calendar) (I : Finset ℕ) := I.biUnion fun i => lifted i (F i)

def charge (F : Calendar) (n : ℕ) (T : ℕ → ℕ) :=
  ∑ l ∈ range (n+1), ways (F n) (lifted l (F l)) (T (band l))

def Pays (F : Calendar) (n k : ℕ) : Prop := ∀ T, charge F n T ≤ k

variable {F G : Calendar} {H : ℕ} {S : Finset ℕ} {I : Finset ℕ}

lemma Ready.weaken (h : Ready H a F) (hk : k ≤ a) (hH : H ≤ C) :
    Ready C k F := fun _ hi => (h _ (hi.trans_le hk)).mono hH

lemma Pays.mono (h : Pays F n k) (hle : k ≤ m) : Pays F n m :=
  fun T => (h T).trans hle

lemma Pays.copy (h : Pays F n k) (he : ∀ i ≤ n, G i = F i) : Pays G n k := by
  intro T
  apply le_trans _ (h T)
  exact sum_le_sum (fun i hi => by rw [he n le_rfl,he i (Nat.le_of_lt_succ (mem_range.mp hi))])

lemma Ready.volume (h : Ready H a F) (hI : ∀ i ∈ I, i < a) :
    (past F I).card ≤ 64*H*2^a := by
  refine (card_biUnion_le ..).trans ?_
  calc
    _ ≤ ∑ i ∈ I, 64*H*2^i := by
      apply sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact (lifted_size ..).trans (Nat.mul_le_mul_left _ (h i (hI i hi)).size)
    _ ≤ _ := by
      rw [← mul_sum]
      exact Nat.mul_le_mul_left _ (Nat.geomSum_lt (by decide) hI).le

lemma Ready.span (h : Ready H a F) (hI : ∀ i ∈ I, i < a) (hy : y ∈ past F I) :
    y < 68*4^a := by
  obtain ⟨i,hi,hy⟩ := mem_biUnion.mp hy
  exact ((h i (hI i hi)).span hy).2.trans_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (by decide) (hI _ hi).le))

lemma window (hl : 4^i ≤ y) (hu : y < 136*4^i) :
    i ∈ Icc (Nat.log 4 y - 3) (Nat.log 4 y) := by
  have hp := lt_of_lt_of_le (by positivity : 0 < 4^i) hl
  have hs : Nat.log 4 y < i+4 := Nat.log_lt_of_lt_pow hp.ne' (by
    rw [pow_add,mul_comm]
    exact hu.trans_le (Nat.mul_le_mul_right _ (by decide : 136 ≤ 4^4)))
  exact mem_Icc.mpr ⟨by omega,Nat.le_log_of_pow_le (by decide) hl⟩

lemma Ready.overlap (h : Ready H a F) (hI : ∀ i ∈ I, i < a) (y : ℕ) :
    (I.filter fun i => y ∈ lifted i (F i)).card ≤ 4 := by
  refine (card_le_card (t:= Icc (Nat.log 4 y - 3) (Nat.log 4 y)) ?_).trans
    (by rw [Nat.card_Icc]; omega)
  intro i hi
  obtain ⟨hi,hy⟩ := mem_filter.mp hi
  obtain ⟨hl,hu⟩ := (h i (hI i hi)).span hy
  exact window hl (by omega)

lemma Ready.one (h : Ready H a F) (hI : ∀ i ∈ I, i < a)
    (J : Finset ℕ) (hJ : J ⊆ I) (S : Finset ℕ) (t : ℕ) :
    (∑ i ∈ J, ways S (lifted i (F i)) t) ≤ 4*ways S (past F I) t := by
  let V := solutions S (past F I) t
  calc
    _ ≤ ∑ i ∈ J, ∑ z ∈ V, if z.2 ∈ lifted i (F i) then 1 else 0 := by
      apply sum_le_sum
      intro i hi
      rw [sum_boole,Nat.cast_id]
      apply card_le_card
      intro z hz
      obtain ⟨⟨hx,hy⟩,he⟩ := mem_solutions.mp hz
      exact mem_filter.mpr ⟨mem_solutions.mpr ⟨⟨hx,mem_biUnion.mpr ⟨i,hJ hi,hy⟩⟩,he⟩,hy⟩
    _ ≤ ∑ _ ∈ V, 4 := by
      rw [sum_comm]
      apply sum_le_sum
      intro z _
      rw [sum_boole,Nat.cast_id]
      exact h.overlap (fun i hi => hI i (hJ hi)) _
    _ = _ := by simp [V,ways,mul_comm]

lemma Ready.groups (h : Ready H a F) (hI : ∀ i ∈ I, i < a) (J : Finset ℕ)
    (hb : ∀ i ∈ I, band i ∈ J) (T : ℕ → ℕ)
    (hc : ∀ t, ways S (past F I) t ≤ K) :
    (∑ i ∈ I, ways S (lifted i (F i)) (T (band i))) ≤ J.card * (4*K) := by
  rw [← sum_fiberwise_of_maps_to hb]
  calc
    _ ≤ ∑ _ ∈ J, 4*K := by
      apply sum_le_sum
      intro j _
      refine le_trans ?_ ((h.one hI (I.filter fun i => band i = j)
        (filter_subset ..) S (T j)).trans (Nat.mul_le_mul_left _ (hc _)))
      exact sum_le_sum (fun i hi => by rw [(mem_filter.mp hi).2])
    _ = _ := by simp

def near (a : ℕ) := Ico (a/2) a

lemma near_lt (i : ℕ) (hi : i ∈ near a) : i < a := (mem_Ico.mp hi).2

lemma near_band (i : ℕ) (hi : i ∈ near a) :
    band i ∈ Icc (band a - 1) (band a) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hi
  refine mem_Icc.mpr ⟨?_,band_mono hu.le⟩
  have hs : band a < band i + 2 := Nat.log_lt_of_lt_pow (by omega : a ≠ 0) (by
    rw [show band i+2=band i+1+1 by rfl,pow_succ]
    have := band_upper i
    omega)
  omega

lemma Ready.both (h : Ready H a F) (T : ℕ → ℕ)
    (he : ∀ t, ways S (past F (range (a/2))) t ≤ K)
    (hn : ∀ t, ways S (past F (near a)) t ≤ M) :
    (∑ i ∈ range a, ways S (lifted i (F i)) (T (band i))) ≤
      (band a+1)*(4*K) + 2*(4*M) := by
  rw [← sum_range_add_sum_Ico _ (show a/2 ≤ a by omega)]
  apply Nat.add_le_add
  · have hb : ∀ i ∈ range (a/2), i < a := fun i hi => by
      have := mem_range.mp hi; omega
    simpa only [card_range] using
      h.groups hb (range (band a+1))
        (fun i hi => mem_range.mpr (Nat.lt_succ_of_le (band_mono (hb i hi).le))) T he
  · exact (h.groups near_lt _ near_band T hn).trans
      (Nat.mul_le_mul_right _ (by rw [Nat.card_Icc]; omega))

/-- The suffix recursion costs a constant factor, *not* the number of bands. -/
lemma within {P : Finset (Word a)} {σ : ℕ → Word a → ℕ}
    (hP : Deck C P) (hF : ∀ u ≤ v, F (a+u) = join P (G u) (σ (band u)))
    (hb : ∀ u ≤ v, band (a+u) = b)
    (hg : Pays G v R) (T : ℕ → ℕ) :
    (∑ u ∈ range (v+1), ways (F (a+v)) (lifted (a+u) (F (a+u))) (T (band (a+u))))
      ≤ C*R := by
  calc
    _ ≤ ∑ u ∈ range (v+1), ∑ p ∈ Trellis.meet P P (T b : Word a),
        ways (G v) (lifted u (G u)) (residual (T b) p (σ (band v)) (σ (band u))) := by
      apply sum_le_sum
      intro u hu
      have huv := Nat.le_of_lt_succ (mem_range.mp hu)
      rw [hb u huv,hF v le_rfl,hF u huv,lifted_join]
      exact join_ways ..
    _ ≤ ∑ _ ∈ Trellis.meet P P (T b : Word a), R := by
      rw [sum_comm]
      exact sum_le_sum (fun p _ => hg (fun i => residual (T b) p (σ (band v)) (σ i)))
    _ = mixed P P (T b) * R := by simp [mixed]
    _ ≤ _ := Nat.mul_le_mul_right _ (hP.self _)

end Erdos749.Fjord
