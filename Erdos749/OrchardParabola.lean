import Erdos749.OrchardMoore
import Mathlib.Tactic.LinearCombination

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {p n b d r : ℕ} [Fact p.Prime]

def graph (n : ℕ) (g : ZMod p) (x : Tape p) : Tape p :=
  write n (prime p g * read n x ^ 2)

lemma graph_mem (n : ℕ) (g : ZMod p) (x : Tape p) : graph n g x ∈ words p n :=
  write_mem _ _

lemma graph_read (n : ℕ) (g : ZMod p) (x : Tape p) :
    read n (graph n g x) = prime p g * read n x ^ 2 := by
  by_cases hn : 0 < n
  · apply read_write hn
    exact (cell p n).mul_mem (in_cell.mpr (prime_fixed g))
      ((cell p n).pow_mem (read_mem n x) _)
  simp [Nat.eq_zero_of_not_pos hn]

lemma graph_eq {x y : Tape p} {g : ZMod p} (h : ∀ i < n, x i = y i) :
    graph n g x = graph n g y := by unfold graph; rw [read_iff.mpr h]

lemma sum_alt {K : Type} [Field K] {a b c d : K} (h : a + b = c + d)
    (he : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) (h2 : (2 : K) ≠ 0) : a = c ∨ a = d := by
  have hh : (2 : K) * ((a - c) * (a - d)) = 0 := by
    linear_combination he + (a - b - c - d) * h
  simpa only [mul_eq_zero, sub_eq_zero] using (mul_eq_zero.mp hh).resolve_left h2

theorem graph_alt {x y u v : Tape p} {g : ZMod p} (hg : g ≠ 0) (hp : 2 < p)
    (hn : 0 < n) (hx : x ∈ words p n) (hu : u ∈ words p n) (hv : v ∈ words p n)
    (h : x + y = u + v) (he : graph n g x + graph n g y = graph n g u + graph n g v) :
    x = u ∨ x = v := by
  have h' := congrArg (read n) h
  have he' := congrArg (read n) he
  rw [read_add, read_add] at h'
  simp only [read_add, graph_read, ← mul_add] at he'
  have hg' : prime p g ≠ 0 := fun h =>
    hg ((prime p).injective (h.trans (map_zero _).symm))
  have h2 : (2 : Sky p) ≠ 0 := by
    have hh := (CharP.cast_eq_zero_iff (Sky p) p 2).not.mpr (Nat.not_dvd_of_pos_of_lt
      (by decide : 0 < 2) hp)
    simpa using hh
  exact (sum_alt h' (mul_left_cancel₀ hg' he') h2).imp (read_inj hn hx hu) (read_inj hn hx hv)

lemma clip_words_add {x y : Tape p} (hx : x ∈ words p n) (hy : y ∈ words p n) :
    x + y ∈ words p n := by
  rw [in_words]
  exact fun i hi => by rw [Pi.add_apply, in_words.mp hx i hi, in_words.mp hy i hi, zero_add]

lemma clip_words_sub {x y : Tape p} (hx : x ∈ words p n) (hy : y ∈ words p n) :
    x - y ∈ words p n := by
  rw [in_words]
  exact fun i hi => by rw [Pi.sub_apply, in_words.mp hx i hi, in_words.mp hy i hi, sub_zero]

lemma unit_scale_graph (n d i : ℕ) (g : ZMod p) (x : Tape p) (hd : Dyad d)
    (he : d * r = n) (hn : 0 < n) (hi : i < r) :
    unit d i (graph n g x) = prime p g * unit d i (graph n 1 x) := by
  let V := (Submodule.span (Sky p)
    (Set.singleton (fun a : ZMod p => prime p a)))
  have hh : ∀ j : Fin r, (fun a : ZMod p =>
      orbit p (d * j.val) (read n (graph n a x))) ∈ V := by
    intro j
    apply Submodule.mem_span_singleton.mpr
    refine ⟨orbit p (d * j.val) (read n x ^ 2), ?_⟩
    ext a
    simp only [graph_read, map_mul, prime_fixed, Pi.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    ((exchange hd he hn (fun a => graph n a x) V).mpr hh ⟨i, hi⟩)
  have h1 := congrFun hc (1 : ZMod p)
  simp only [Pi.smul_apply, smul_eq_mul, map_one, mul_one] at h1
  change unit d i (graph n g x) = _
  rw [← h1, mul_comm]
  exact (congrFun hc g).symm

end Erdos749.Orchard
