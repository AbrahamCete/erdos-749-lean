import Erdos749.Greedy

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Packets

/-!
Two translates per layer suffice. The second translate at layer j
can interact with the first translate at *every* later target layer.
-/

def layer (S : Finset ℕ) (Q j : ℕ) :=
  translate S ((2+j)*Q) ∪ translate S ((2+j)*Q + offset Q (support S) j)

def packet (S : Finset ℕ) (Q K : ℕ) := (range K).biUnion (layer S Q)

lemma span_layer {S : Finset ℕ} {Q j a b : ℕ} (hp : 0 < Q) (hS : S ⊆ range Q)
    (hd : Q ≤ b*(support S).card) (ha : a ∈ layer S Q j) :
    (2+j)*Q ≤ a ∧ a < (6+j)*Q := by
  have hw := (offset_spec hp (support_range hS) hd j).1
  rcases mem_union.mp ha with h | h <;> obtain ⟨x,hx,rfl⟩ := mem_image.mp h <;>
    have h' := mem_range.mp (hS hx) <;> constructor <;> linarith

lemma packet_span {S : Finset ℕ} {Q K a b : ℕ} (hp : 0 < Q) (hS : S ⊆ range Q)
    (hd : Q ≤ b*(support S).card) (ha : a ∈ packet S Q K) :
    2*Q ≤ a ∧ a < (K+6)*Q := by
  obtain ⟨j,hj,h⟩ := mem_biUnion.mp ha
  obtain ⟨h₁,h₂⟩ := span_layer hp hS hd h
  have ht := Nat.mul_le_mul_right Q (mem_range.mp hj).le
  constructor <;> nlinarith

lemma packet_size (S : Finset ℕ) (Q K : ℕ) :
    (packet S Q K).card ≤ 2 * K * S.card := by
  apply card_biUnion_le.trans
  calc
    _ ≤ ∑ _ ∈ range K, (S.card + S.card) := by
      exact sum_le_sum fun _ _ => (card_union_le _ _).trans
        (Nat.add_le_add card_image_le card_image_le)
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring

lemma packet_covered {S : Finset ℕ} {Q K r l : ℕ} (hr : r < Q) (hl : l < K)
    (hn : r ∉ residual Q (support S) (l+1)) :
    (6+l)*Q+r ∈ support (packet S Q K) := by
  obtain ⟨j,hj,z,hz,he⟩ := covered_by hr hn
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_support.mp hz
  let x := a + ((2+j)*Q + offset Q (support S) j)
  let y := b + (2+(l-j))*Q
  have hx : x ∈ packet S Q K := mem_biUnion.mpr
    ⟨j,mem_range.mpr (by omega),mem_union_right _ (mem_image.mpr ⟨a,ha,rfl⟩)⟩
  have hy : y ∈ packet S Q K := mem_biUnion.mpr
    ⟨l-j,mem_range.mpr (by omega),mem_union_left _ (mem_image.mpr ⟨b,hb,rfl⟩)⟩
  refine mem_support.mpr ⟨x,hx,y,hy,?_⟩
  unfold x y
  have h : (l-j)*Q + j*Q = l*Q := by
    rw [← add_mul, Nat.sub_add_cancel (by omega)]
  linarith

def holes (P : Finset ℕ) (N : ℕ) := range N \ support P

theorem packet_holes {S : Finset ℕ} {Q b : ℕ} (hp : 0 < Q) (hS : S ⊆ range Q)
    (hd : Q ≤ b*(support S).card) (K : ℕ) :
    (holes (packet S Q K) ((K+6)*Q)).card ≤ (6+(3*b-1))*Q := by
  let T := support S
  let B := fun l => (residual Q T (l+1)).image (fun r => (6+l)*Q+r)
  have hsub : holes (packet S Q K) ((K+6)*Q) ⊆
      range (6*Q) ∪ (range K).biUnion B := by
    intro n hn
    obtain ⟨h,hh⟩ := mem_sdiff.mp hn
    have hu := mem_range.mp h
    by_cases h₁ : n < 6*Q
    · exact mem_union_left _ (mem_range.mpr h₁)
    have h₂ : 6 ≤ n/Q := (Nat.le_div_iff_mul_le hp).mpr (le_of_not_gt h₁)
    have h₃ : n/Q < K+6 := (Nat.div_lt_iff_lt_mul hp).mpr hu
    let l := n/Q - 6
    have hl : l < K := by omega
    have he : (6+l)*Q + n%Q = n := by
      rw [show 6+l = n/Q by omega, mul_comm, add_comm, Nat.mod_add_div]
    refine mem_union_right _ (mem_biUnion.mpr
      ⟨l,mem_range.mpr hl, mem_image.mpr ⟨n%Q,?_,he⟩⟩)
    by_contra hn'
    exact hh (he ▸ packet_covered (Nat.mod_lt n hp) hl hn')
  apply ((card_le_card hsub).trans (card_union_le _ _)).trans
  have hb : ((range K).biUnion B).card ≤ ∑ j ∈ range K, (residual Q T (j+1)).card :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  rw [card_range]
  have hc := cumulative_residual hp (support_range hS) hd K
  unfold T at hb
  rw [add_mul]
  omega

lemma window_count {K c Q U t n : ℕ} (f : ℕ → ℕ) (hp : 0 < Q)
    (hu : ∀ j, f j ≤ U)
    (hr : ∀ j, 0 < f j → (t+j)*Q ≤ n ∧ n < (t+j+c)*Q) :
    ∑ j ∈ range K, f j ≤ c * U := by
  let I := (range K).filter (fun j => f j ≠ 0)
  have he (j : ℕ) (hj : j ∈ I) : t+j ≤ n/Q ∧ n/Q < t+j+c := by
    obtain ⟨hl,hh⟩ := hr j (Nat.pos_of_ne_zero (mem_filter.mp hj).2)
    exact ⟨(Nat.le_div_iff_mul_le hp).mpr hl, (Nat.div_lt_iff_lt_mul hp).mpr hh⟩
  have hc : I.card ≤ c := by
    apply le_trans _ (card_range c).le
    refine card_le_card_of_injOn (fun j => n/Q - (t+j)) ?_ ?_
    · intro j hj
      have := he j hj
      exact mem_range.mpr (by dsimp; omega)
    · intro i hi j hj h
      have hi' := he i hi
      have hj' := he j hj
      dsimp at h
      omega
  have hh : ∑ j ∈ I, f j = ∑ j ∈ range K, f j := sum_filter_of_ne (fun _ _ h => h)
  rw [← hh]
  apply (sum_le_sum (s := I) fun j _ => hu j).trans
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

lemma layer_self {S : Finset ℕ} {k : ℕ} (h : ∀ n, ways S S n ≤ 2*k) (Q i j n : ℕ) :
    ways (layer S Q i) (layer S Q j) n ≤ 8*k := by
  unfold layer
  apply (ways_union_left _ _ _ _).trans
  apply (Nat.add_le_add (ways_union _ _ _ _) (ways_union _ _ _ _)).trans
  apply (Nat.add_le_add (Nat.add_le_add (ways_translates h _ _ _) (ways_translates h _ _ _))
    (Nat.add_le_add (ways_translates h _ _ _) (ways_translates h _ _ _))).trans
  omega

theorem packet_self {S : Finset ℕ} {Q k b : ℕ} (hp : 0 < Q) (hS : S ⊆ range Q)
    (hd : Q ≤ b*(support S).card) (h : ∀ n, ways S S n ≤ 2*k) (K n : ℕ) :
    ways (packet S Q K) (packet S Q K) n ≤ 64*k*K := by
  apply (ways_biUnion (packet S Q K) (layer S Q) (range K) n).trans
  calc
    _ ≤ ∑ _ ∈ range K, 8*(8*k) := by
      refine sum_le_sum fun i _ => ?_
      rw [ways_comm]
      apply (ways_biUnion _ _ _ _).trans
      refine window_count (n := n) (t := 4+i) _ hp (fun j => layer_self h Q i j n) ?_
      intro j hj
      obtain ⟨x,hx⟩ := card_pos.mp hj
      obtain ⟨⟨ha,hb⟩,he⟩ := mem_solutions.mp hx
      obtain ⟨hx₁,hx₂⟩ := span_layer hp hS hd ha
      obtain ⟨hy₁,hy₂⟩ := span_layer hp hS hd hb
      constructor <;> linarith
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring

theorem packet_mixed {D S : Finset ℕ} {Q k b : ℕ} (hp : 0 < Q) (hS : S ⊆ range Q)
    (hd : Q ≤ b*(support S).card) (hD : D ⊆ range Q) (h : ∀ n, ways D S n < k) (K n : ℕ) :
    ways D (packet S Q K) n ≤ 10*k := by
  apply (ways_biUnion _ _ _ _).trans
  rw [show 10*k = 5*(k+k) by ring]
  refine window_count (n := n) (t := 2) _ hp ?_ ?_
  · intro j
    apply (ways_union _ _ _ _).trans
    exact Nat.add_le_add (ways_translate (fun n => (h n).le) _ _)
      (ways_translate (fun n => (h n).le) _ _)
  · intro j hj
    obtain ⟨x,hx⟩ := card_pos.mp hj
    obtain ⟨⟨ha,hb⟩,he⟩ := mem_solutions.mp hx
    obtain ⟨hy₁,hy₂⟩ := span_layer hp hS hd hb
    have := mem_range.mp (hD ha)
    constructor <;> linarith

end Erdos749.Packets
