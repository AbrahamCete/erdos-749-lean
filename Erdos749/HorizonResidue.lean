import Erdos749.HorizonFrame

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Horizon

open Mosaic Quint Localize Sextet
variable {X Y S T D P Q I U Z : V} {i j q m n k N R H L s t a₁ a₂ a₃ : ℕ}
  {a : Coin} {K δ σ c b : ℝ} {C G : Finset V}
  {B u r ε : ℝ}

def atSum (q : ℕ) (S : V) (n : ℕ) :=
  (S ×ˢ S).filter fun z => (z.1+z.2)%q = n

def freq (q : ℕ) (S : V) (n : ℕ) := ((atSum q S n).card : ℝ)

/-- The anchor residue i allows one freely chosen residue and two
whole ordered pairs in the same residue-sum fibre. -/
abbrev Tag := ℕ × (ℕ × ℕ) × (ℕ × ℕ)
def tags (i q : ℕ) (S : V) : Finset Tag :=
  (S ×ˢ (S ×ˢ S) ×ˢ (S ×ˢ S)).filter fun z =>
    (z.2.1.1 + z.2.1.2)%q = (i+z.1)%q ∧ (z.2.2.1 + z.2.2.2)%q = (i+z.1)%q

lemma total_freq (hq : 0 < q) (S : V) :
    ∑ n ∈ range q, freq q S n = (S.card:ℝ)^2 := by
  have hh (z) (_ : z ∈ S ×ˢ S) : (z.1+z.2)%q ∈ range q := mem_range.mpr (Nat.mod_lt _ hq)
  simpa [freq,atSum,sq] using sum_fiberwise_of_maps_to hh (fun _ => (1:ℝ))

lemma tag_count (i q : ℕ) (S : V) :
    ((tags i q S).card : ℝ) = ∑ j ∈ S, freq q S ((i+j)%q) ^ 2 := by
  have he (j) (y : (ℕ × ℕ) × (ℕ × ℕ)) :
      (j,y) ∈ tags i q S ↔ j ∈ S ∧ y ∈
        atSum q S ((i+j)%q) ×ˢ atSum q S ((i+j)%q) := by
    simp only [tags,mem_filter,mem_product,atSum]
    tauto
  have hi (z) (hz : z ∈ tags i q S) : z.1 ∈ S := (he _ _ |>.mp hz).1
  have hj (j) (hj : j ∈ S) :
      (tags i q S).filter (fun z => z.1 = j) =
        {j} ×ˢ (atSum q S ((i+j)%q) ×ˢ atSum q S ((i+j)%q)) := by
    ext ⟨x,y⟩
    simp only [mem_filter,he,mem_product,mem_singleton]
    by_cases h : x = j
    · simp [h,hj]
    simp [h]
  have hh := sum_fiberwise_of_maps_to hi (fun _ => (1:ℝ))
  rw [sum_const,nsmul_eq_mul,mul_one] at hh
  rw [← hh]
  refine sum_congr rfl fun j hJ => ?_
  rw [hj j hJ]
  simp [freq,sq]

lemma total_tags (hq : 0 < q) (S : V) :
    (∑ i ∈ S, ((tags i q S).card:ℝ)) = ∑ n ∈ range q, freq q S n ^ 3 := by
  simp_rw [tag_count]
  rw [← sum_product']
  have hh (z) (_ : z ∈ S ×ˢ S) : (z.1+z.2)%q ∈ range q := mem_range.mpr (Nat.mod_lt _ hq)
  rw [← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun n hn => ?_
  have hi (z) (hz : z ∈ atSum q S n) : freq q S ((z.1+z.2)%q) ^ 2 = freq q S n ^ 2 := by
    rw [(mem_filter.mp hz).2]
  change ∑ z ∈ atSum q S n, freq q S ((z.1+z.2)%q)^2 = _
  rw [sum_congr rfl hi,sum_const,nsmul_eq_mul,pow_succ' (freq q S n) 2,freq]

/-- An elementary real cubic-moment bound, with no asymptotic averaging. -/
lemma third_sum (hq : 0 < q) (S : V) :
    (S.card:ℝ)^6 ≤ q^2 * ∑ n ∈ range q, freq q S n ^ 3 := by
  let x := (S.card:ℝ)^2
  have hh (n) (_ : n ∈ range q) :
      3*x^2*(q*freq q S n) ≤ (q*freq q S n)^3 + 2*x^3 := by
    have hu : 0 ≤ freq q S n := by unfold freq;positivity
    have hx : 0 ≤ x := by unfold x;positivity
    linarith only [mul_nonneg (sq_nonneg (q*freq q S n-x))
      (show 0 ≤ q*freq q S n+2*x by positivity)]
  have he := sum_le_sum hh
  simp only [mul_pow,sum_add_distrib,← Finset.mul_sum,total_freq hq,sum_const,
    card_range,nsmul_eq_mul] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < q by exact_mod_cast hq)
  unfold x at he
  linarith only [he]

lemma popular (hq : 0 < q) (hs : S.Nonempty) :
    ∃ i ∈ S, (S.card:ℝ)^5 ≤ q^2 * (tags i q S).card := by
  obtain ⟨i,hi,hh⟩ := S.exists_max_image (fun j => (tags j q S).card) hs
  refine ⟨i,hi,?_⟩
  have he := sum_le_card_nsmul S (fun j => ((tags j q S).card:ℝ))
    ((tags i q S).card:ℝ) (fun j hj => by exact_mod_cast hh j hj)
  rw [total_tags hq,nsmul_eq_mul] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.card by exact_mod_cast card_pos.mpr hs)
  linarith only [third_sum hq S,mul_le_mul_of_nonneg_left he (sq_nonneg (q:ℝ))]

end Erdos749.Moment.Horizon
