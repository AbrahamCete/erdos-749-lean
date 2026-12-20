import Erdos749.ZenithDeck

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Zenith

open Mosaic Quint Localize Sextet
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c : M} {τ : ℝ}


/-- σ is the vertex price, ρ pays a triple or a single, and Ω is charged
only for the very first move of an exceptional row. -/
structure Capacity (a : Coin) (N : ℕ) (σ ρ K Ω : ℝ) : Prop where
  pos : 0 < σ
  tiny : σ ≤ ρ
  small : ρ ≤ 1
  large : 10000000000000000 ≤ K
  one : 1 ≤ Ω
  point : ∀ i, a.p i ≤ σ
  conv : ∀ n, a.total n ≤ 2
  third : (∑ i ∈ range N, a.p i ^ 3) ≤ ρ
  second : (∑ i ∈ range N, a.p i ^ 2) ≤ Ω

lemma Capacity.kp (h : Capacity a N σ ρ K Ω) : 0 < K := by linarith [h.large]
lemma Capacity.rp (h : Capacity a N σ ρ K Ω) : 0 < ρ := h.pos.trans_le h.tiny
lemma Capacity.op (h : Capacity a N σ ρ K Ω) : 0 < Ω := by linarith [h.one]

lemma Capacity.size (h : Capacity a N σ ρ K Ω) : Size a N σ (K*Ω) := by
  refine ⟨h.pos,h.tiny.trans h.small,h.point,?_,?_⟩
  · exact le_trans (by linarith [h.large] : 10000000000 ≤ K)
      (le_mul_of_one_le_right h.kp.le h.one)
  exact mul_le_mul (by linarith [h.large]) h.second
    (sum_nonneg fun _ _ => sq_nonneg _) h.kp.le

lemma Capacity.known (h : Capacity a N σ ρ K Ω) (hp : P.card ≤ 30) :
    weightSum a (knownPairs P) ≤ K/4 := by
  apply (sum_image_le_of_nonneg (fun _ _ => wt_pos a _)).trans
  rw [sum_sigma]
  have hh (n) (_ : n ∈ values P) :
      ∑ i ∈ slots n, wt a {i,n-i} ≤ 2 := by
    refine le_trans (le_of_eq ?_) (h.conv n)
    refine sum_congr rfl fun i hi => ?_
    have he : i < (n+1)/2 := mem_range.mp hi
    rw [wt,prod_insert (by simp;omega),prod_singleton,Coin.prob]
  apply (sum_le_card_nsmul _ _ _ hh).trans
  rw [nsmul_eq_mul]
  have hv : ((values P).card:ℝ) ≤ 900 := by
    exact_mod_cast (card_image₂_le _ _ _).trans (Nat.mul_le_mul hp hp)
  linarith only [hv,h.large]

lemma Capacity.single (h : Capacity a N σ ρ K Ω) (hp : P.card ≤ 30) :
    weightSum a (forcedSet P) ≤ K/8*σ := by
  have hh (i : ℕ) (_ : i ∈ book P) : wt a {i} ≤ σ := by simpa [wt] using h.point i
  apply (sum_image_le_of_nonneg (fun _ _ => wt_pos a _)).trans
  apply (sum_le_card_nsmul _ _ _ hh).trans
  rw [nsmul_eq_mul]
  have hu : ((book P).card:ℝ) ≤ 2000000 := by exact_mod_cast book_count (P := P) (by omega)
  exact mul_le_mul_of_nonneg_right (by linarith [h.large]) h.pos.le

lemma bonus_price (a : Coin) (hp : P.card ≤ 30) (i : ℕ) :
    ∑ z ∈ bonus a P i, wt a (triple ⟨i,z⟩) ≤ 4000000000000 * a.p i ^ 3 := by
  have hh (z) (hz : z ∈ bonus a P i) : wt a (triple ⟨i,z⟩) ≤ a.p i ^ 3 := by
    obtain ⟨h1,h2,h3,h4,h5⟩ := (mem_filter.mp hz).2
    have hu := a.pos i
    rw [show triple ⟨i,z⟩ = {i,z.1,z.2} from rfl,wt,
      prod_insert (by simp [Ne.symm h1,Ne.symm h2]),prod_insert (by simp [Ne.symm h3]),
      prod_singleton,show a.p i ^ 3 = a.p i * (a.p i * a.p i) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h4 h5 (a.pos _) hu) hu
  have he := book_count (P := insert i P) ((card_insert_le _ _).trans (by omega))
  have hcnt : (bonus a P i).card ≤ 4000000000000 :=
    (card_le_card (filter_subset _ _)).trans (by rw [card_product];exact Nat.mul_le_mul he he)
  apply (sum_le_card_nsmul _ _ _ hh).trans
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcnt) (pow_nonneg (a.pos _) _)

lemma Capacity.threes (h : Capacity a N σ ρ K Ω) (hp : P.card ≤ 30) :
    weightSum a (triples a P N) ≤ K/8*ρ := by
  apply (sum_image_le_of_nonneg (fun _ _ => wt_pos a _)).trans
  rw [sum_sigma]
  apply (sum_le_sum (s := range N) fun i _ => bonus_price a hp i).trans
  rw [← Finset.mul_sum]
  exact mul_le_mul (by linarith [h.large]) h.third (sum_nonneg fun i _ =>
    pow_nonneg (a.pos _) _) (by linarith [h.large])

lemma Capacity.light (h : Capacity a N σ ρ K Ω) (hp : P.card ≤ 30) :
    weightSum a (light a P N) ≤ K/4*ρ := by
  apply (split_le a fun _ hd => mem_union.mp hd).trans
  have hk := h.kp
  linarith [h.single hp,h.threes hp,mul_le_mul_of_nonneg_left h.tiny hk.le]

lemma Capacity.deck (h : Capacity a N σ ρ K Ω) (hp : P.card ≤ 30) :
    weightSum a (deck a P N) ≤ K/2 := by
  apply (split_le a fun _ hd => mem_union.mp hd).trans
  linarith [h.light hp,h.known hp,mul_le_of_le_one_right h.kp.le h.small]

end Erdos749.Moment.Zenith
