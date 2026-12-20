import Erdos749.HarborVariance

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Harbor
open Trellis

open scoped BigOperators
open Function
variable {G : Type} [AddCommGroup G] {s t : Finset G} {x y z : G} {C k v : ℕ}

variable [Fintype G]
variable {D : Family G k} {p q : Match k} {u : Phase G k}

def gather (D : Family G k) : Finset G := univ.biUnion D
def paint (D : Family G k) (u : Phase G k) : Family G k := fun i => slide (D i) (u i)

def lost (s : Finset G) := #{z | mixed s s z = 0}

omit [Fintype G] [AddCommGroup G] in
lemma gathered {i : Tags k} {x : G} (h : x ∈ D i) : x ∈ gather D :=
  mem_biUnion.mpr ⟨i, mem_univ _, h⟩

omit [Fintype G] [AddCommGroup G] in
lemma gather_size (hs : ∀ i, (D i).card = v) :
    (gather D).card ≤ 2*k*v := by
  refine (card_biUnion_le ..).trans ?_
  simp [hs, Tags]

omit [Fintype G] in
lemma no_hit (h : mixed (gather (paint D u)) (gather (paint D u)) z = 0) :
    total D z u = 0 := by
  apply sum_eq_zero
  intro p _
  unfold score
  rw [← mixed_shift]
  suffices hh : mixed (paint D u (a p)) (paint D u (b p)) z = 0 from Nat.cast_eq_zero.mpr hh
  by_contra! hh
  obtain ⟨x,hx,y,hy,he⟩ := mixed_hit.mp (Nat.pos_of_ne_zero hh)
  have := mixed_hit.mpr ⟨x,gathered hx,y,gathered hy,he⟩
  omega

lemma lost_average (hs : ∀ i, (D i).card = v) (hc : Opposite D C)
    (hm : 0 < mean G k v) :
    (𝔼 u, (lost (gather (paint D u)) : ℝ)) ≤ Fintype.card G * (C / mean G k v) := by
  simp only [lost, ← tick_total, avg_sum]
  have h (z : G) : (𝔼 u, tick (mixed (gather (paint D u)) (gather (paint D u)) z = 0)) ≤
      C / mean G k v := by
    refine le_trans ?_ (misses hs hc hm z)
    apply avg_le
    intro u
    by_cases hz : mixed (gather (paint D u)) (gather (paint D u)) z = 0
    · simp [hz, no_hit hz]
    · rw [tick_not hz]
      exact tick_nonneg _
  simpa using sum_le_sum (s := univ) (fun z _ => h z)

lemma coverage (hs : ∀ i, (D i).card = v) (hc : Opposite D C) (hm : 0 < mean G k v)
    {η : ℝ} (hη : 0 < η) (h : 4*C ≤ η * mean G k v) :
    Safe (fun u => (lost (gather (paint D u)) : ℝ) ≤ η * Fintype.card G) (1/4) := by
  refine le_trans (prob_markov (f := fun u => (lost (gather (paint D u)) : ℝ))
    (fun _ => Nat.cast_nonneg _) (by positivity : 0 < η * Fintype.card G)
    (fun _ hh => (not_le.mp hh).le)) ?_
  apply (div_le_div_of_nonneg_right (lost_average hs hc hm) (by positivity)).trans
  have hp : (0 : ℝ) < Fintype.card G := by positivity
  field_simp
  linarith

end Erdos749.Harbor
