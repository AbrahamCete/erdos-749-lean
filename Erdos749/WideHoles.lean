import Erdos749.WideDigit

open Erdos749.FiniteTest
open Finset Real Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Packed
open scoped Classical Topology
noncomputable section
namespace Erdos749.Wide

/-! The missing sums are themselves one packed polynomial. Mask the
high bits after subtracting the ordered pair convolution from a bias. -/

variable {w M N n : ℕ} {F G : Finset ℕ}

def mon (w : ℕ) (F : Finset ℕ) := ∑ i ∈ F, lane w^i

def encode (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x :: xs => (1 <<< ((w+1)*x)) + encode w xs

lemma encode_eq {xs : List ℕ} (h : xs.Nodup) : encode w xs = mon w xs.toFinset := by
  rw [mon,List.sum_toFinset _ h]
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [encode,shift,ih (List.nodup_cons.mp h).2,List.map_cons,List.sum_cons]

lemma conv (h : F ⊆ range N) (g : G ⊆ range N) :
    mon w F * mon w G = pack w (2*N) (ways F G) := by
  have hh : ∀ t ∈ F ×ˢ G, total t ∈ range (2*N) := by
    intro t ht
    obtain ⟨hl,hr⟩ := mem_product.mp ht
    have := mem_range.mp (h hl)
    have := mem_range.mp (g hr)
    rw [mem_range,total]; omega
  calc
    _ = ∑ t ∈ F ×ˢ G, lane w ^ total t := by
      rw [mon, mon, sum_product, sum_mul]
      simp only [total, pow_add, mul_sum]
    _ = _ := by
      rw [← sum_fiberwise_of_maps_to hh, pack]
      apply sum_congr rfl
      intro i _
      calc
        _ = ∑ _t ∈ solutions F G i, lane w^i := by
          apply sum_congr rfl
          intro t ht
          rw [(mem_filter.mp ht).2]
        _ = _ := by rw [sum_const, smul_eq_mul, ways]

lemma single (h : F ⊆ range N) :
    mon w F = pack w N (fun i => if i ∈ F then 1 else 0) := by
  rw [pack, mon]
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  congr 1
  ext i
  exact (mem_filter.trans (and_iff_right_of_imp (fun hi => h hi))).symm

lemma high_bits {f : ℕ → ℕ} (h : ∀ i < M, f i < lane w) (hN : N ≤ M) :
    pack w M f &&& top w N =
      2^w * mon w ((range N).filter (fun i => 2^w ≤ f i)) := by
  rw [single (filter_subset _ _),scale,top,flat]
  have hl (i : ℕ) (_ : i < N) : 2^w * (if i ∈ (range N).filter
      (fun j => 2^w ≤ f j) then 1 else 0) < lane w := by
    split
    · simpa only [mul_one] using small w
    · rw [mul_zero]; have := two w; omega
  apply Nat.eq_of_testBit_eq
  intro j
  let k := j % (w+1)
  let n := j / (w+1)
  have hk : k ≤ w := Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))
  have hj : j = k + (w+1)*n := (Nat.mod_add_div _ _).symm
  rw [hj,Nat.testBit_and]
  by_cases hn : n < N
  · rw [bit (fun _ _ => small w) hn hk,bit hl hn hk,Nat.testBit_two_pow]
    simp only [mem_filter, mem_range, hn, true_and]
    by_cases hw : w = k
    · rw [← hw]
      simp only [decide_true, Bool.and_true]
      have he := compare h (hn.trans_le hN)
      split
      · rename_i hyes
        rw [he.mpr hyes,mul_one,Nat.testBit_two_pow,decide_eq_true rfl]
      · rename_i hno
        simp [Bool.eq_false_iff.mpr (mt he.mp hno)]
    · split <;> simp [hw]
  · rw [over (fun _ _ => small w) (le_of_not_gt hn),over hl (le_of_not_gt hn),Bool.and_false]

def gaps (w N : ℕ) (xs : List ℕ) :=
  ((top w (2*N) - encode w xs ^ 2) &&& top w N) / 2^w

lemma gap_eq {xs : List ℕ} (hd : xs.Nodup) (hF : xs.toFinset ⊆ range N) (hN : N ≤ 2^w) :
    gaps w N xs = mon w (holes xs.toFinset N) := by
  have hf (i : ℕ) (_ : i < 2*N) : ways xs.toFinset xs.toFinset i ≤ 2^w :=
    (ways_card_left _ _ _).trans ((card_le_card hF).trans (by simpa using hN))
  have he (i : ℕ) (_ : i < 2*N) : 2^w - ways xs.toFinset xs.toFinset i < lane w :=
    (Nat.sub_le _ _).trans_lt (small w)
  rw [gaps,encode_eq hd,sq,conv hF hF,top,flat,sub hf,
    high_bits he (by omega),Nat.mul_div_right _ (by positivity)]
  congr 1
  ext i
  rw [mem_filter,holes,Finset.mem_sdiff]
  apply and_congr_right
  intro hi
  have hh := hf i (by have := mem_range.mp hi; omega)
  constructor
  · intro hm h
    obtain ⟨a,ha,b,hb,hs⟩ := mem_support.mp h
    have hp : 0 < ways xs.toFinset xs.toFinset i :=
      card_pos.mpr ⟨(a,b),mem_solutions.mpr ⟨⟨ha,hb⟩,hs⟩⟩
    omega
  · intro h
    by_contra! hlt
    have hp : 0 < ways xs.toFinset xs.toFinset i := by omega
    obtain ⟨p,hp⟩ := card_pos.mp hp
    obtain ⟨⟨ha,hb⟩,hs⟩ := mem_solutions.mp hp
    exact h (mem_support.mpr ⟨_,ha,_,hb,hs⟩)

end Erdos749.Wide
