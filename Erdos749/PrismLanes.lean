import Erdos749.PrismTile
import Erdos749.CoinLimit

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Prism

/-! Give each retained residue a copy of the central-binomial
profile. The ordinary (not cyclic) ordered convolution is the
exact number of residue pairs which have already started. -/

variable {L n i j x : ℕ} {S : Finset ℕ}

def lane (L i x : ℕ) := if x%L = i then central (x/L) else 0
def Walk (L n : ℕ) (r : ℕ × ℕ) := ∃ k, n = r.1+r.2+L*k
def tracks (L : ℕ) (S : Finset ℕ) (n : ℕ) := (S ×ˢ S).filter (Walk L n)

lemma trace (hx : x ≤ n) (hi : x%L=i) (hj : (n-x)%L=j) :
    n = i+j+L*(x/L+(n-x)/L) := by
  rw [← hi,← hj,mul_add]
  have := Nat.mod_add_div x L
  have := Nat.mod_add_div (n-x) L
  omega

lemma along_lane (hi : i < L) (hj : j < L) (n : ℕ) :
    ∑ x ∈ range (n+1), lane L i x * lane L j (n-x) =
      if Walk L n (i,j) then 1 else 0 := by
  by_cases hw : Walk L n (i,j)
  · rw [ite_eq_left hw]
    obtain ⟨k,hk⟩ := hw
    dsimp only at hk
    have he (t) (ht : t ∈ range (k+1)) :
        n = i+L*t+(j+L*(k-t)) := by
      have hh := congrArg (L * ·) (Nat.add_sub_of_le (show t ≤ k by rw [mem_range] at ht; omega))
      rw [mul_add] at hh
      omega
    let T := (range (n+1)).filter (fun x => x%L=i ∧ (n-x)%L=j)
    have hc : ∑ x ∈ range (n+1), lane L i x * lane L j (n-x) =
        ∑ x ∈ T, central (x/L) * central ((n-x)/L) := by
      unfold T
      rw [sum_filter]
      refine sum_congr rfl fun x _ => ?_
      unfold lane
      split_ifs <;> simp_all only [not_true_eq_false, and_false, false_and,
        zero_mul,mul_zero, and_self]
    rw [hc,← raw_sum k]
    symm
    apply sum_bij (fun t _ => i+L*t)
    · intro t ht
      have hh := he t ht
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),(pieces hi t).1,
        by rw [show n-(i+L*t)=j+L*(k-t) by omega]; exact (pieces hj _).1⟩
    · intro t _ s _ hh
      exact (pair_inj hi hi hh).2
    · intro x hx
      obtain ⟨hx,h₁,h₂⟩ := mem_filter.mp hx
      have hs := trace (show x ≤ n by rw [mem_range] at hx; omega) h₁ h₂
      have ht := Nat.eq_of_mul_eq_mul_left (show 0 < L by omega)
        (show L*(x/L+(n-x)/L)=L*k by omega)
      exact ⟨x/L,mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_add_right _ _).trans_eq ht)),by rw [← h₁,Nat.mod_add_div]⟩
    intro t ht
    have hh := he t ht
    rw [show n-(i+L*t)=j+L*(k-t) by omega,(pieces hi t).2,(pieces hj _).2]
    rfl
  rw [ite_eq_right hw]
  apply sum_eq_zero
  intro x hx
  unfold lane
  split_ifs with h₁ h₂
  · exact (hw ⟨_,trace (by rw [mem_range] at hx; omega) h₁ h₂⟩).elim
  all_goals simp

def pulse (L : ℕ) (S : Finset ℕ) (x : ℕ) := ∑ i ∈ S, lane L i x

lemma pulse_eq (L x : ℕ) (S : Finset ℕ) :
    pulse L S x = if x%L ∈ S then central (x/L) else 0 := by
  simp [pulse,lane]

lemma tally (hS : S ⊆ range L) (n : ℕ) :
    ∑ x ∈ range (n+1), pulse L S x * pulse L S (n-x) = ((tracks L S n).card:ℝ) := by
  have he (x : ℕ) :
      pulse L S x * pulse L S (n-x) = ∑ r ∈ S ×ˢ S, lane L r.1 x * lane L r.2 (n-x) := by
    rw [sum_product]
    simp only [pulse,Finset.mul_sum,Finset.sum_mul]
    rw [sum_comm]
  simp_rw [he]
  rw [sum_comm,tracks,← sum_boole]
  refine sum_congr rfl fun ⟨i,j⟩ hr => ?_
  exact along_lane (mem_range.mp (hS (mem_product.mp hr).1))
    (mem_range.mp (hS (mem_product.mp hr).2)) n

lemma tracks_le (hS : S ⊆ range L) (n) :
    (tracks L S n).card ≤ (wide L S n).card := by
  have h (r) (hr : r ∈ tracks L S n) : r.1+r.2 ≡ n [MOD L] := by
    obtain ⟨k,hk⟩ := (mem_filter.mp hr).2
    simp [Nat.ModEq,hk]
  apply card_le_card_of_injOn Prod.fst
  · intro r hr
    obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hr).1
    exact mem_filter.mpr ⟨hi,r.2,hj,0,by omega,h r hr⟩
  intro r hr s hs he
  exact Prod.ext he ((Nat.ModEq.add_left_cancel (congrArg (· % L) he)
    ((h r hr).trans (h s hs).symm)).eq_of_lt_of_lt
    (mem_range.mp (hS (mem_product.mp (mem_filter.mp hr).1).2))
    (mem_range.mp (hS (mem_product.mp (mem_filter.mp hs).1).2)))

lemma track_floor (hL : 0 < L) (hS : S ⊆ range L) (N : ℕ) :
    (N/L-2)*S.card^2 ≤ ∑ n ∈ range N, (tracks L S n).card := by
  let k := N/L-2
  have hh (r : ℕ × ℕ) (hr : r ∈ S ×ˢ S) :
      k ≤ ((range N).filter (fun n => Walk L n r)).card := by
    have hx := mem_range.mp (hS (mem_product.mp hr).1)
    have hy := mem_range.mp (hS (mem_product.mp hr).2)
    rw [← card_range k]
    apply card_le_card_of_injOn (fun i => r.1+r.2+L*i)
    · intro i hi
      have hh := Nat.mul_le_mul_left L (show i+2 ≤ N/L by
        have h : i < k := mem_range.mp hi
        unfold k at h
        omega)
      have := hh.trans (Nat.mul_div_le N L)
      rw [mul_add,mul_two] at this
      exact mem_filter.mpr ⟨mem_range.mpr (show r.1+r.2+L*i < N by omega),i,rfl⟩
    exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hL (Nat.add_left_cancel he)
  have he : (N/L-2)*S.card^2 = ∑ _ ∈ S ×ˢ S, k := by
    simp [k,sq]
    ring
  rw [he]
  refine (sum_le_sum hh).trans_eq ?_
  simp only [tracks,card_filter]
  rw [sum_comm]

lemma floor_real (hL : 0 < L) (hS : S ⊆ range L) (N : ℕ) :
    ((N:ℝ)/L-3)*S.card^2 ≤ ∑ n ∈ range N, ((tracks L S n).card:ℝ) := by
  have hh : ((N/L-2:ℕ):ℝ)*S.card^2 ≤ ∑ n ∈ range N, ((tracks L S n).card:ℝ) :=
    by exact_mod_cast track_floor hL hS N
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hh
  have he := Nat.mod_add_div N L
  have h₁ := Nat.mod_lt N hL
  have h₂ := Nat.mul_le_mul_left L (show N/L ≤ (N/L-2)+2 by omega)
  rw [mul_add,mul_two] at h₂
  have ht : N ≤ (N/L-2+3)*L := by rw [add_mul,mul_comm (N/L-2)]; omega
  rw [sub_le_iff_le_add,div_le_iff₀ (by exact_mod_cast hL : (0:ℝ)<L)]
  exact_mod_cast ht

end Erdos749.Moment.Prism
