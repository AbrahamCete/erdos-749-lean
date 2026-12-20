import Erdos749.HaloWear

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Halo

open Mosaic Quint Localize Sextet Zenith
variable {P X Y Z D A B U S T F J I : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}
  {G E : Finset V} {ε ρ κ γ Ω : ℝ}
  {b c d q : M} {τ : ℝ}
  {e f W G₀ X₀ Y₀ : V} {u v t : ℕ} {ψ : M →ₗ[ℝ] ℝ}

/-- The diagonal is counted once, with the same price as an off-diagonal
unordered representation. -/
def tray (n : ℕ) := if n%2 = 0 then insert {n/2} (pairsAt n) else pairsAt n

def score (G : Finset V) : M := ∑ e ∈ G, Marked.test e

lemma score_strict (n) : score (pairsAt n) = strict n := by
  have hh : Set.InjOn (fun i => ({i,n-i} : V)) ↑(slots n) := by
    intro i hi j hj he
    dsimp at he
    have := (slot n i).mp hi; have := (slot n j).mp hj
    have h1 : i ∈ ({j,n-j}:V) := he ▸ mem_insert_self _ _
    have h2 : j ∈ ({i,n-i}:V) := he.symm ▸ mem_insert_self _ _
    simp only [mem_insert,mem_singleton] at h1 h2
    omega
  rw [score,pairsAt,sum_image hh]
  ext F
  simp only [Finset.sum_apply,Marked.test,strict,count,hits]
  have hx (i) : ({i,n-i}:V) ⊆ F ↔ i ∈ F ∧ n-i ∈ F := by
    rw [insert_subset_iff,singleton_subset_iff]
  simp only [hx,sum_boole]

lemma strict_e (h : e ∈ pairsAt n) : e.card = 2 := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  exact card_pair ((slot _ _).mp hi).ne

lemma score_tray (n) : score (tray n) = Shield.hits8 n := by
  have hx : ({n/2}:V) ∉ pairsAt n := fun h => by
    have := strict_e h; simp at this
  rw [Shield.hits8,← score_strict,tray]
  split
  next hn =>
    rw [score,sum_insert hx,add_comm]
    unfold score
    congr 1
    ext F
    simp [Shield.D,diag,hn,Marked.test]
  next hn =>
    have hh : Shield.D n = 0 := by ext; simp [Shield.D,diag,hn]
    rw [hh,add_zero]

lemma strict_chip (h : e ∈ pairsAt n) :
    Chip n e ∧ e.Nonempty ∧ e ⊆ range (n+1) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp h
  have := (slot n i).mp hi
  refine ⟨?_,⟨i,mem_insert_self _ _⟩,insert_subset (mem_range.mpr (by omega))
    (singleton_subset_iff.mpr (mem_range.mpr (by omega)))⟩
  intro j hj
  simp only [mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl
  · exact ⟨by omega,rfl⟩
  exact ⟨by omega,by rw [show n-(n-i) = i by omega,pair_comm]⟩

lemma tray_chip (h : e ∈ tray n) :
    Chip n e ∧ e.Nonempty ∧ e ⊆ range (n+1) := by
  rw [tray] at h
  split at h
  next hn =>
    rcases mem_insert.mp h with rfl|h
    · refine ⟨?_,singleton_nonempty _,singleton_subset_iff.mpr (mem_range.mpr (by omega))⟩
      intro i hi; rw [mem_singleton.mp hi]
      exact ⟨by omega,by simp [show n-n/2=n/2 by omega]⟩
    exact strict_chip h
  exact strict_chip h

lemma tray_seen (h : e ∈ tray n) (hv : view {n} {n/2} F = view {n} {n/2} Y) :
    e ⊆ F ↔ e ⊆ Y := by
  have hs : e = {n/2} ∨ e ∈ pairsAt n := by
    rw [tray] at h
    split at h
    · exact mem_insert.mp h
    exact Or.inr h
  obtain ⟨h1,h2⟩ := view_eq.mp hv
  rcases hs with rfl|hs
  · rw [← inter_eq_right,h1,inter_eq_right]
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  have he : i ∈ hits n F ↔ i ∈ hits n Y := by rw [h2 n (mem_singleton_self _)]
  simpa only [hits,mem_filter,hi,true_and,insert_subset_iff,singleton_subset_iff] using he

lemma score_mono (h : G ⊆ E) (F : V) : score G F ≤ score E F := by
  simp only [score,Finset.sum_apply]
  apply sum_le_sum_of_subset_of_nonneg h
  intro e _ _
  rw [Marked.test]
  split <;> norm_num

def upper (G : Finset V) : M := fun F => 4 - score G F

lemma upper_gate (h : G ⊆ tray n) (L) : Gate n L (upper G) := by
  have hh (F) : score G F ≤ Shield.hits8 n F := by rw [← score_tray];exact score_mono h _
  constructor
  · intro F Y _ _ hv
    simp only [upper,score,Finset.sum_apply]
    congr 1
    refine sum_congr rfl fun e he => ?_
    simp only [Marked.test,tray_seen (h he) hv]
  · intro F hf;exact sub_nonneg.mpr ((hh F).trans ((Shield.cap n F).mpr (hf.2 n)))
  intro F _ hc
  have he : Shield.hits8 n F ≤ 3 := by
    rw [Shield.hits8,Pi.add_apply,strict,Shield.D]
    have hd : diag n F ≤ 1 := by unfold diag; split <;> omega
    exact_mod_cast (show count n F + diag n F ≤ 3 by omega)
  unfold upper; linarith [hh F]

def prices : M := fun e => if e = ∅ then 4 else -1

lemma upper_line (h : G ⊆ tray n) (hl : n < L) :
    Line n (range L) (insert ∅ G) prices ∧ panel (insert ∅ G) prices = upper G := by
  have hn (e) (he : e ∈ G) : e ≠ ∅ := (tray_chip (h he)).2.1.ne_empty
  constructor
  · constructor
    · intro e he
      rcases mem_insert.mp he with rfl|hg
      · exact fun _ hi => False.elim (notMem_empty _ hi)
      exact (tray_chip (h hg)).1
    · intro e he
      rcases mem_insert.mp he with rfl|hg
      · exact empty_subset _
      exact (tray_chip (h hg)).2.2.trans (range_mono hl)
    · intro e _; rw [prices];split <;> norm_num
  have h0 : (∅ : V) ∉ G := fun h => hn _ h rfl
  rw [panel,sum_insert h0]
  ext F
  simp only [upper,score,Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rw [show prices ∅ * Marked.test ∅ F = 4 by simp [prices,Marked.test],
    sub_eq_add_neg,← sum_neg_distrib]
  exact congrArg (4 + ·) (sum_congr rfl fun e he => by simp [prices,hn e he])

lemma trim (G : Finset V) (N) (F : V) :
    upper (G.filter (· ⊆ range N)) F = upper G (range N ∩ F) := by
  simp only [upper,score,Finset.sum_apply,sum_filter,Marked.test,subset_inter_iff]
  congr 1
  refine sum_congr rfl fun e _ => ?_
  split <;> simp_all

theorem Uniform.any (h : Uniform a R δ σ ρ τ)
    (hp : Exposure.Polynomial 5 N d) (hg : G ⊆ tray n) :
    0 ≤ Crown.law a R τ (range N) (d^2 * upper G) := by
  apply h.global (n:=n) hp
  intro L _ hn
  have hs := (filter_subset (fun e => e ⊆ range N) G).trans hg
  obtain ⟨hl,he⟩ := upper_line hs hn
  exact ⟨_,_,hl,by rw [he];exact upper_gate hs _,by rw [he];exact trim _ _⟩

/-- Full order-six upper localizer for the rounded cap, not only
square positivity or the cubic localizer available at order four. -/
theorem Uniform.upper (h : Uniform a R δ σ ρ τ) (hp : Exposure.Polynomial 5 N d) (n) :
    Crown.law a R τ (range N) (d^2 * Shield.hits8 n) ≤ 4 * Crown.law a R τ (range N) (d^2) := by
  have hh := h.any hp (subset_refl (tray n))
  have he : d^2 * Halo.upper (tray n) = (4:ℝ) • (d^2) - d^2 * Shield.hits8 n := by
    funext F
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Halo.upper,score_tray]
    ring
  rwa [he,map_sub,map_smul,smul_eq_mul,sub_nonneg] at hh

end Erdos749.Moment.Halo
