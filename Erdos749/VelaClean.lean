import Erdos749.VelaPair

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Vela

open Mosaic Quint Localize Sextet Zenith Halo
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

  {μ β : ℝ}
  {w : Draw}

def cards (m n : ℕ) (X : V) := keys m (keys n X)
def spent (m n : ℕ) (X Y : V) := Burn (cards m n X) (Y \ X)

lemma cards_sub (m n X) : X ⊆ cards m n X := (into _ _).trans (into _ _)
lemma cards_m (m n X) : m ∈ values (cards m n X) := present _ _
lemma cards_n (m n X) : n ∈ values (cards m n X) := values_mono (into _ _) (present _ _)

lemma frozen (hx : X ∈ mini N m U) (hy : Y ∈ mini N m U)
    (hb : ¬ spent m n X Y) (ht : t ≠ m) :
    (t ∈ values (cards m n X) → r (X ∪ Y) t = r X t) ∧ r (X ∪ Y) t < 8 := by
  obtain ⟨h1,h2⟩ := mini_iff.mp hx
  obtain ⟨h3,h4⟩ := mini_iff.mp hy
  have hc := (card_le_card (sdiff_subset (s:=Y) (t:=X))).trans (short_iff.mp h3).2
  have hh := two_step (cards_sub m n X) (mem_insert_self _ _) (cards_m m n X)
    (complements h2 h4) hc hb ht
  rw [show X ∪ (Y \ X) = X ∪ Y by ext; simp] at hh
  have hn := (no_more X t).trans (short_iff.mp h1).2
  exact ⟨hh.1,by rcases hh.2 with he|he <;> omega⟩

lemma common_hits (hx : X ∈ mini N m U) (hy : Y ∈ mini N m U)
    (hb : ¬ spent m n X Y) (hb' : ¬ spent m n Y X) (ht : n ≠ m) :
    count n (X ∪ Y) = count n (X ∩ Y) ∧ r (X ∪ Y) n ≤ 5 := by
  have h1 := (frozen hx hy hb ht).1 (cards_n m n X)
  have h2 := (frozen hy hx hb' ht).1 (cards_n m n Y)
  rw [union_comm Y X] at h2
  have hh := hits_grown subset_union_left h1.symm
  have hk := hits_grown subset_union_right h2.symm
  refine ⟨congrArg Finset.card (Subset.antisymm ?_
    (hits_grow (inter_subset_left.trans subset_union_left) n)),
    h1.le.trans ((no_more X n).trans (short_iff.mp (mini_iff.mp hx).1).2)⟩
  intro i hi
  obtain ⟨ht,hl,hr⟩ := mem_filter.mp (show i ∈ hits n X by rwa [hh])
  obtain ⟨_,ha,hb⟩ := mem_filter.mp (show i ∈ hits n Y by rwa [hk])
  exact mem_filter.mpr ⟨ht,mem_inter.mpr ⟨hl,ha⟩,mem_inter.mpr ⟨hr,hb⟩⟩

lemma no_diag (hs : Sparse a δ σ) (h : Band (a.total n) β) (hw : wt a X ≠ 0) :
    r X n = 2*count n X := by
  rw [r,ordered,diag]
  split
  next hh =>
    have hh' := hs.mid (n/2) (fun hg => hw (prod_eq_zero hh.2 hg))
    rw [show 2*(n/2)=n by omega] at hh'
    linarith only [hh',h.low]
  rw [add_zero]

lemma flat (hx : X ∈ mini N n U) (hy : Y ∈ mini N n U) (hb : ¬ spent n n X Y) (k) :
    bumped (X ∪ Y) n k = shade (r (X ∪ Y) n + 2*k) := by
  rw [bumped_prod (subset_insert n _) (mem_insert_self _ _),prod_eq_one,one_mul]
  intro t ht
  exact ite_eq_left (frozen hx hy hb (mem_erase.mp ht).1).2

def drift (a : Coin) (n : ℕ) (β : ℝ) (Z : V) :=
  ((count n Z:ℝ)-1+β)*Mosaic.weight a Z + wt a Z * bumped Z n 1 * a.total n

lemma near (h : Band (a.total n) β) (hs : Sparse a δ σ)
    (hx : X ∈ mini N n U) (hy : Y ∈ mini N n U) (hb : ¬ spent n n X Y) :
    drift a n β (X ∪ Y) =
      wt a (X ∪ Y) * factor (a.total n) β (count n (X ∪ Y)) := by
  unfold drift Mosaic.weight
  by_cases hw : wt a (X ∪ Y) = 0
  · simp [hw]
  rw [← bumped_zero (X ∪ Y) n,flat hx hy hb,flat hx hy hb,no_diag hs h hw]
  have hc : count n (X ∪ Y) ≤ 4 := by
    rw [count,hit_union (mini_iff.mp hx).2 (mini_iff.mp hy).2]
    exact (card_union_le _ _).trans (Nat.add_le_add (two_slots (mini_iff.mp hx).1 n)
      (two_slots (mini_iff.mp hy).1 n))
  interval_cases ht : count n (X ∪ Y) <;> norm_num [shade,factor] <;> ring

lemma far (a : Coin) (β : ℝ) (hx : X ∈ mini N m U) (hy : Y ∈ mini N m U)
    (hb : ¬ spent m n X Y) (hb' : ¬ spent m n Y X) (ht : n ≠ m) :
    drift a n β (X ∪ Y) =
      (a.total n-1+β+count n (X ∩ Y)) * Mosaic.weight a (X ∪ Y) := by
  obtain ⟨hh,hc⟩ := common_hits hx hy hb hb' ht
  have hr : Mosaic.rate (r (X ∪ Y) n) 1 = 1 := by
    unfold Mosaic.rate shade
    rw [ite_eq_left (show r (X ∪ Y) n+2*1 < 8 by omega),
      ite_eq_left (show r (X ∪ Y) n < 8 by omega),div_one]
  rw [drift,hh,bumped,hr,Mosaic.weight]
  ring

end Erdos749.Moment.Vela
