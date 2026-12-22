import Erdos749.GroveChoice

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Grove
open Larch Fjord Trellis Harbor Packets

variable {a b c d e h i j k l m n p q r s t u v w x y z C D H J K L M N R T W : ℕ}

/-! Fit any unbounded-from-below tail, even a nonmonotone one.
No count at a small exceptional target is exempted. -/

variable {f G : ℕ → ℕ} {S : Calendar} {w j V : ℕ → ℕ} {I I' : Set ℕ}

def fund (K : ℕ) (G : ℕ → ℕ) (i : ℕ) :=
  ((range (i/2+1)).filter (fun b => ∀ t ≥ 4^(2^i), K*(10002*2^b) ≤ G t)).sup id

lemma fund_small (K : ℕ) (G : ℕ → ℕ) (i : ℕ) : fund K G i ≤ i/2 :=
  Finset.sup_le (fun _ hb => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hb).1))

lemma fund_mono (K : ℕ) (G : ℕ → ℕ) : Monotone (fund K G) := by
  intro i l hl
  apply sup_mono
  intro b hb
  obtain ⟨hb,hh⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨range_mono (Nat.succ_le_succ (Nat.div_le_div_right hl)) hb,
    fun t ht => hh t ((Nat.pow_le_pow_right (by decide)
      (Nat.pow_le_pow_right (by decide) hl)).trans ht)⟩

lemma fund_ok (hh : 1 ≤ fund K G i) (ht : 4^(2^i) ≤ t) :
    K*(10002*2^(fund K G i)) ≤ G t := by
  let L := (range (i/2+1)).filter (fun b => ∀ t ≥ 4^(2^i), K*(10002*2^b) ≤ G t)
  have hl : L.Nonempty := by
    by_contra hn
    have he := not_nonempty_iff_eq_empty.mp hn
    change 1 ≤ L.sup id at hh
    simp [he] at hh
  obtain ⟨b,hb,he⟩ := exists_mem_eq_sup L hl id
  change fund K G i = b at he
  rw [he]
  exact (mem_filter.mp hb).2 t ht

lemma fund_grows (K : ℕ) (hg : Tendsto G atTop atTop) :
    Tendsto (fund K G) atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨T,hT⟩ := eventually_atTop.mp (tendsto_atTop.mp hg (K*(10002*2^b)))
  filter_upwards [eventually_ge_atTop (T+2*b)] with i hi
  apply le_sup (f:=id)
  refine mem_filter.mpr ⟨mem_range.mpr (by omega),fun t ht => hT t ?_⟩
  have he : T ≤ 2^i := (show T ≤ i by omega).trans Nat.lt_two_pow_self.le
  exact he.trans ((Nat.lt_pow_self (by decide : 1 < 4)).le.trans ht)

lemma Layout.subset (h : Layout I S w j) (hs : I' ⊆ I) : Layout I' S w j :=
  ⟨fun _ ha => h.gap _ (hs ha),fun _ ha _ hb => h.next _ (hs ha) _ (hs hb),
    fun _ ha => h.size _ (hs ha),fun _ ha => h.span _ (hs ha)⟩

lemma best_layout (hf : Monotone f) (hs : ∀ a, S a ⊆ range (best f a)) :
    Layout (openSet f) S (width f) (tilt f) :=
  (pitched hf (S:=S) (U:=best f) (fun a _ => hs a)).subset (fun _ ha => best_fits ha)

def Shield (A : Set ℕ) (f : ℕ → ℕ) :=
  ∀ t, 0 < sumRep A t → ∃ a ∈ openSet f, Inside a (width f a) t

theorem gauge :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ G : ℕ → ℕ,
      ∃ A : Set ℕ, (∀ t, sumRep A t ≤ G t) ∧
        (∀ a ∈ openSet (fund K G), Run A a (best (fund K G) a)) ∧ Shield A (fund K G) := by
  obtain ⟨K,hK,ht⟩ := transfer
  refine ⟨K,hK,fun G => ?_⟩
  let f := fund K G
  have hp (a : ℕ) : ∃ S ⊆ range (best f a),
      (∀ t, ways S S t ≤ quota f a) ∧ ∀ t < best f a, t ∈ support S := best_exact ..
  choose S hs hh using hp
  obtain ⟨A,hc,hq⟩ := ht (best_layout (fund_mono K G) hs)
    (V:=quota f) (fun a _ => (hh a).1)
  refine ⟨A,fun t => ?_,fun a ha => hc.run ha (hh a).2,fun t ht => ?_⟩
  case refine_2 =>
    obtain ⟨a,ha,hin,_⟩ := hq t ht
    exact ⟨a,ha,hin⟩
  rcases Nat.eq_zero_or_pos (sumRep A t) with hz|hz
  · rw [hz]; exact Nat.zero_le _
  obtain ⟨a,ha,hin,hl⟩ := hq t hz
  have h₁ := band_lower ha.1.1.ne'
  have h₂ := (Nat.pow_le_pow_right (by decide : 0 < 4) h₁).trans hin.1
  refine hl.trans (le_trans ?_ (fund_ok ha.2.1 h₂))
  apply Nat.mul_le_mul_left
  have h₃ := mesh_cost f a
  unfold Larch.fee at h₃
  change 2^f (band a) + toll a (mesh f a/5000) ≤ 10002*2^f (band a)
  omega

end Erdos749.Grove
