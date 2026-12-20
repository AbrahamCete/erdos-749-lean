import Erdos749.VelaGuide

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

def target (a : Coin) (β : ℝ) (m n : ℕ) : Matrix := fun X Y =>
  if n = m then wt a (X ∪ Y) * factor (a.total n) β (count n (X ∪ Y)) else away a n β X Y

def debt (a : Coin) (m n : ℕ) : Matrix := fun X Y =>
  if spent m n X Y then wt a (X ∪ Y) else 0

lemma debt_nn (a : Coin) (m n X Y) : 0 ≤ debt a m n X Y := by
  unfold debt; split
  · exact wt_pos _ _
  exact le_rfl

lemma target_bound (h : Band (a.total n) β) (hx : X ∈ short N) (m Y) :
    |target a β m n X Y| ≤ 4*wt a (X ∪ Y) := by
  unfold target;split
  · rw [abs_mul,abs_of_nonneg (wt_pos a _),abs_of_nonneg (h.factor_bound _).1,mul_comm]
    exact mul_le_mul_of_nonneg_right (h.factor_bound _).2 (wt_pos a _)
  exact bound_away h hx Y

lemma target_price (h : Band (a.total n) β) (hs : Sparse a δ σ)
    (hx : X ∈ mini N m U) (hy : Y ∈ mini N m U) :
    |drift a n β (X ∪ Y) - target a β m n X Y| ≤
      12*(debt a m n X Y + debt a m n Y X) := by
  have hh := (short_iff.mp (mini_sub _ _ _ hx)).2
  have hg := (short_iff.mp (mini_sub _ _ _ hy)).2
  have ht := (abs_sub _ _).trans (add_le_add
    (bound_drift h ((card_union_le _ _).trans (Nat.add_le_add hh hg)))
    (target_bound h (mini_sub _ _ _ hx) m Y))
  have hl := debt_nn a m n X Y
  have hr := debt_nn a m n Y X
  by_cases hb : spent m n X Y
  · rw [show debt a m n X Y = wt a (X ∪ Y) from ite_eq_left hb]
    linarith only [ht,hr]
  by_cases hc : spent m n Y X
  · rw [show debt a m n Y X = wt a (Y ∪ X) from ite_eq_left hc,union_comm Y X]
    linarith only [ht,hl]
  have he : drift a n β (X ∪ Y) = target a β m n X Y := by
    unfold target
    split
    next ht => subst m;exact near h hs hx hy hb
    next ht => exact far a β hx hy hb hc ht
  rw [he,sub_self,abs_zero]
  positivity

lemma target_close (h : Band (a.total n) β) (hs : Sparse a δ σ) (hs' : σ ≤ 1)
    (hx : X ∈ mini N m U) (hy : Y ∈ mini N m U) :
    |target a β m n X Y - guide h m U X Y| ≤ 192*σ*wt a (X ∪ Y) := by
  unfold target guide
  by_cases ht : n = m
  · subst m
    rw [ite_eq_left rfl,ite_eq_left rfl,abs_sub_comm]
    exact ideal_close h hs hs' hx hy
  rw [ite_eq_right ht,ite_eq_right ht,sub_self,abs_zero]
  exact mul_nonneg (mul_nonneg (by norm_num) hs.size_pos.le) (wt_pos _ _)

lemma discrepancy (h : Band (a.total n) β) (st : Stocked a N R δ σ ρ K Ω τ)
    (hx : X ∈ mini N m U) (hy : Y ∈ mini N m U) (hs : range N ⊆ range L) (hn : n < L) :
    |amplitude (Mosaic.E a R (range L)) (tilt n β) X Y - guide h m U X Y| ≤
      2412*σ*wt a (X ∪ Y) + 12*(debt a m n X Y + debt a m n Y X) := by
  have h1 := measured st.stock.toSparse (mini_sub _ _ _ hx) (mini_sub _ _ _ hy)
    ((by decide : 12 ≤ 40).trans st.room) hs hn β
  have h2 := target_price h st.stock.toSparse hx hy
  have h3 := target_close h st.stock.toSparse (st.cap.tiny.trans st.cap.small) hx hy
  rw [abs_le] at *
  constructor <;> linarith only [h1,h2,h3]

end Erdos749.Moment.Vela
