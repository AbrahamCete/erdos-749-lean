import Erdos749.OrchardPlot

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]
variable {s : Layout}
open Submodule

/-- All operations below use the same homogeneous coordinates, regardless
of the target data and of the constant shift in any check. -/
theorem forms {T : Type} (x : T → Tape p) (V : Submodule (Sky p) (T → Sky p))
    (hd : Dyad d) (he : d * r = n) (hn : 0 < n) (hs : Clean r s) :
    (∀ i : Fin r, (fun t => spot d i.val (s i.val) (x t)) ∈ V) ↔
      (∀ j : Fin r, (fun t => orbit p (d * j.val) (read n (x t))) ∈ V) :=
  (spot_exchange x V hd hs).symm.trans (exchange hd he hn x V)

theorem spot_scale (g : ZMod p) (x : Tape p) (hd : Dyad d)
    (he : d * r = n) (hn : 0 < n) (hs : Clean r s) (i : Fin r) :
    spot d i.val (s i.val) (graph n g x) =
    prime p g * spot d i.val (s i.val) (graph n 1 x) := by
  let V := span (Sky p) {fun a : ZMod p => prime p a}
  have hh : ∀ j : Fin r, (fun a : ZMod p =>
      unit d j.val (graph n a x)) ∈ V := by
    intro j
    apply Submodule.mem_span_singleton.mpr
    refine ⟨unit d j.val (graph n 1 x), ?_⟩
    ext a
    exact (mul_comm _ _).trans (unit_scale_graph n d j.val a x hd he hn j.isLt).symm
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    ((spot_exchange (fun a => graph n a x) V hd hs).mp hh i)
  have h1 := congrFun hc (1 : ZMod p)
  simp only [Pi.smul_apply, smul_eq_mul, map_one, mul_one] at h1
  rw [← h1, mul_comm]
  exact (congrFun hc g).symm

lemma spot_linear (p : ℕ) [Fact p.Prime] (hd : Dyad d)
    (he : d * r = n) (hn : 0 < n) (hs : Clean r s) (j : Fin r) :
    (fun x : Tape p => orbit p (d * j.val) (read n x)) ∈ linear (coordinate p d r s) :=
  (forms id _ hd he hn hs).mp (fun i => var_mem _ i) j

lemma spot_square (p : ℕ) [Fact p.Prime] (hd : Dyad d)
    (he : d * r = n) (hn : 0 < n) (hs : Clean r s) (i : Fin r) :
    (fun x : Tape p => spot d i.val (s i.val) (graph n 1 x)) ∈
      linear (coordinate p d r s) ^ 2 := by
  apply (forms (fun x : Tape p => graph n 1 x) _ hd he hn hs).mpr _ i
  intro j
  simp only [graph_read, map_one, one_mul, map_pow]
  exact Submodule.pow_mem_pow _ (spot_linear p hd he hn hs j) 2

lemma constant_flat {K ι T : Type} [Field K] (z : ι → T → K) (a : K) :
    (fun _ : T => a) ∈ flat z :=
  (le_sup_left : (1 : Submodule K (T → K)) ≤ flat z)
    (Submodule.mem_one.mpr ⟨a, rfl⟩)

lemma spot_affine (g : ZMod p) (y : Tape p) (hd : Dyad d)
    (he : d * r = n) (hn : 0 < n) (hs : Clean r s) (i : Fin r) :
    (fun x => spot d i.val (s i.val) (graph n g (y - x) - graph n g x)) ∈
      flat (coordinate p d r s) := by
  apply (forms (fun x => graph n g (y - x) - graph n g x) _ hd he hn hs).mpr _ i
  intro j
  let c := orbit p (d * j.val) (read n y)
  let a := prime p g
  let z := coordinate p d r s
  have hh : (fun x => orbit p (d * j.val)
      (read n (graph n g (y - x) - graph n g x))) =
      (fun _ => a * c ^ 2) - (2 * a * c) •
        (fun x => orbit p (d * j.val) (read n x)) := by
    ext x
    simp only [read_sub, graph_read, map_sub, map_mul, map_pow, prime_fixed,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, a, c]
    ring
  rw [hh]
  exact (flat z).sub_mem (constant_flat _ _) ((flat z).smul_mem _
    ((le_sup_right : linear z ≤ flat z) (spot_linear p hd he hn hs j)))

theorem spot_injective (hd : Dyad d) (he : d * r = n) (hn : 0 < n) (hs : Clean r s)
    {x y : Tape p} (hx : x ∈ words p n) (hy : y ∈ words p n)
    (h : ∀ i, coordinate p d r s i x = coordinate p d r s i y) : x = y := by
  let V := LinearMap.ker (LinearMap.proj (R := Sky p) (φ := fun _ => Sky p) x -
    LinearMap.proj (R := Sky p) (φ := fun _ => Sky p) y :
    (Tape p → Sky p) →ₗ[Sky p] Sky p)
  have h' : ∀ i, coordinate p d r s i ∈ V := fun i =>
    LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h i))
  have hr : 0 < r := Nat.pos_of_ne_zero fun hr => by simp [← he, hr] at hn
  have hz : (fun x : Tape p => orbit p (d * 0) (read n x)) ∈ V :=
    (forms id V hd he hn hs).mp h' ⟨0, hr⟩
  apply read_inj hn hx hy
  have hh := LinearMap.mem_ker.mp hz
  change orbit p (d * 0) (read n x) - orbit p (d * 0) (read n y) = 0 at hh
  simpa [orbit, sub_eq_zero] using hh

end Erdos749.Orchard
