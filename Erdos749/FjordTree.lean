import Erdos749.FjordLedger

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-! Finite calendars of exact dyadic length. The branching need not
divide the exponent: the last split may have fewer children. -/

variable {F G U : Calendar} {H J : ℕ}

def allowance (J d b m : ℕ) := J^(d+1)*(m+1)*2^b

structure Panel (C J d b m N : ℕ) (F : Calendar) : Prop where
  ready : Ready (C^d) N F
  peak : ∀ i < N, load F i ≤ J^(d+1)*pace m
  sum : totalLoad F N ≤ allowance J d b m*N

lemma allowance_mono {b' : ℕ} (hJ : 1 ≤ J) (hd : d ≤ e) (hb : b ≤ b') (hm : m ≤ n) :
    allowance J d b m ≤ allowance J e b' n :=
  Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_right hJ (by omega)) (by omega))
    (Nat.pow_le_pow_right (by decide) hb)

lemma Panel.raise (h : Panel C J d b m N F) (hr : Resources C J) (hd : d ≤ e)
    (hm : m ≤ n) : Panel C J e b n N F :=
  ⟨h.ready.weaken le_rfl (Nat.pow_le_pow_right hr.fleet.pos hd),
   fun i hi => (h.peak i hi).trans (Nat.mul_le_mul (Nat.pow_le_pow_right hr.pos (by omega))
     (pace_mono hm)),
   h.sum.trans (Nat.mul_le_mul_right _ (allowance_mono hr.pos hd le_rfl hm))⟩

lemma atom_load : load (fun _ => {0}) 0 ≤ 64 := by
  apply Pays.le
  intro T
  simp only [charge,zero_add,sum_range_one]
  refine (card_filter_le _ _).trans ?_
  rw [card_product,card_singleton,one_mul]
  simpa only [card_singleton,mul_one] using lifted_size 0 {0}

lemma atom_panel (hr : Resources C J) (b : ℕ) : Panel C J 0 b 0 1 (fun _ => {0}) := by
  have he : 64 ≤ J^(0+1) := by simpa using hr.large
  refine ⟨fun i hi => ?_,fun i hi => ?_,?_⟩
  · have : i = 0 := by omega
    subst i
    exact atom (hr.power 0)
  · have : i = 0 := by omega
    subst i
    exact atom_load.trans (he.trans (Nat.le_mul_of_pos_right _ (by decide)))
  · rw [totalLoad,sum_range_one,mul_one,allowance,zero_add,mul_one]
    exact atom_load.trans (he.trans (Nat.le_mul_of_pos_right _ (by positivity)))

lemma row_cost (hr : Resources C J) (hw : w ≤ m) (hm : m ≤ b+w) (ha : a ≤ 2^m)
    (hg : Panel C J d b m (2^w) G)
    (hu : ∀ v < 2^w, load U (a+v) ≤ levy C (C^(d+1))*price a v + C*load G v) :
    (∑ v ∈ range (2^w), load U (a+v)) ≤ allowance J (d+1) b m * 2^w := by
  have he : 2^m ≤ 2^b*2^w := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hm
  let V := (m+1)*(2^b*2^w)
  have he' : (∑ v ∈ range (2^w), price a v) ≤ 4*V :=
    (sum_price ha hw).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ he))
  calc
    _ ≤ ∑ v ∈ range (2^w), (levy C (C^(d+1))*price a v + C*load G v) :=
      sum_le_sum (fun v hv => hu v (mem_range.mp hv))
    _ ≤ levy C (C^(d+1))*(4*V) + C*(allowance J d b m*2^w) := by
      rw [sum_add_distrib,← mul_sum,← mul_sum]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ he') (Nat.mul_le_mul_left _ hg.sum)
    _ = (4*levy C (C^(d+1)) + C*J^(d+1))*V := by unfold allowance V; ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (hr.reserve d)).trans (by
      unfold allowance V
      exact le_of_eq (by ring))

lemma row (hr : Resources C J) (hw : w ≤ m) (hm : m ≤ b+w) (ha : a ≤ 2^m)
    (hW : 2^w ≤ a) (hb : ∀ u < 2^w, band (a+u) = k)
    (hf : Ready (C^(d+1)) a F) (hg : Panel C J d b m (2^w) G) :
    ∃ U : Calendar, (∀ i < a, U i = F i) ∧
      (∀ v < 2^w, Tile (C^(d+1)) (a+v) (U (a+v)) ∧ load U (a+v) ≤ J^(d+1+1)*pace m) ∧
      (∑ v ∈ range (2^w), load U (a+v)) ≤ allowance J (d+1) b m * 2^w := by
  obtain ⟨U,he,hu⟩ := append hr.fleet (hr.power _) hf hg.ready
    (Nat.pow_le_pow_right hr.fleet.pos (Nat.le_succ d)) hW
    (le_trans (by exact Nat.one_le_two_pow) hW) hb
  refine ⟨U,he,fun v hv => ⟨by rw [pow_succ']; exact (hu v hv).1,?_⟩,
    row_cost hr hw hm ha hg (fun v hv => (hu v hv).2)⟩
  calc
    _ ≤ _ := (hu v hv).2
    _ ≤ 4*levy C (C^(d+1))*pace m + C*(J^(d+1)*pace m) :=
      Nat.add_le_add (Nat.mul_le_mul (by omega) (price_top ha v))
        (Nat.mul_le_mul_left _ (hg.peak v hv))
    _ ≤ _ := by
      rw [← mul_assoc C,← add_mul]
      exact Nat.mul_le_mul_right _ (hr.reserve d)

lemma extend (hr : Resources C J) (hw : w ≤ m) (hm : m ≤ b+w) (ha : k*2^w ≤ 2^m)
    (hk : k ≠ 0) (hf : Panel C J (d+1) b m (k*2^w) F)
    (hg : Panel C J d b m (2^w) G) :
    ∃ U, Panel C J (d+1) b m ((k+1)*2^w) U := by
  obtain ⟨U,he,hu,hs⟩ := row hr hw hm ha (Nat.le_mul_of_pos_left _ (by omega))
    (fun _ h => band_block hk h) hf.ready hg
  rw [add_mul,one_mul]
  refine ⟨U,fun i hi => ?_,fun i hi => ?_,?_⟩
  · by_cases h : i < k*2^w
    · rw [he _ h]; exact hf.ready _ h
    · have h' := (hu (i-k*2^w) (by omega)).1
      rwa [Nat.add_sub_of_le (by omega : k*2^w ≤ i)] at h'
  · by_cases h : i < k*2^w
    · rw [load_copy (fun j hj => he _ (hj.trans_lt h))]
      exact hf.peak _ h
    · have h' := (hu (i-k*2^w) (by omega)).2
      rwa [Nat.add_sub_of_le (by omega : k*2^w ≤ i)] at h'
  · rw [totalLoad_step,totalLoad_copy he,mul_add]
    exact Nat.add_le_add hf.sum hs

theorem tree (hr : Resources C J) (hd : m ≤ b*d) :
    ∃ F, Panel C J d b m (2^m) F := by
  induction d generalizing m with
  | zero =>
    have : m = 0 := by simpa using hd
    subst m
    exact ⟨_,atom_panel hr b⟩
  | succ d ih =>
    let w := m-b
    have hw : w ≤ m := Nat.sub_le ..
    have hm : m ≤ b+w := by unfold w; omega
    obtain ⟨G,hG⟩ := ih (m:=w) (by rw [mul_add,mul_one] at hd; unfold w; omega)
    have hg := hG.raise hr le_rfl hw
    have aux (k : ℕ) (hk : 0 < k) (ha : k*2^w ≤ 2^m) :
        ∃ F, Panel C J (d+1) b m (k*2^w) F := by
      induction k with
      | zero => omega
      | succ k ihk =>
        by_cases h : k = 0
        · rw [h,zero_add,one_mul]
          exact ⟨G,hg.raise hr (Nat.le_succ d) le_rfl⟩
        have ha' := (Nat.mul_le_mul_right _ (Nat.le_succ k)).trans ha
        obtain ⟨F,hF⟩ := ihk (by omega) ha'
        exact extend hr hw hm ha' h hF hg
    have he : 2^(m-w)*2^w = 2^m := by rw [← pow_add,Nat.sub_add_cancel hw]
    simpa only [he] using aux _ (by positivity) he.le

end Erdos749.Fjord
