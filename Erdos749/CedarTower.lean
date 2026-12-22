import Erdos749.CedarScan

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x' y' : Tape p}

/-! Change coordinates over *any suffix of the factor label*.
In particular, a new k-way merge can be priced in dimension k. -/

def piece (b : Rod) (i : ℕ) (x : Tape p) : Sky p := scan b (clip (b.size*i) b.size x)

lemma piece_mem (b : Rod) (i : ℕ) (x : Tape p) : piece b i x ∈ cell p b.size := scan_mem ..

lemma expansion (p : ℕ) [Fact p.Prime] (q b : Rod) :
    ∃ c : Fin q.size → Sky p, ∀ x : Tape p,
      scan (q.join b) x = ∑ i, c i * piece b i.val x := by
  induction q with
  | dot =>
    rw [Rod.size]
    refine ⟨fun _ => 1, fun x => ?_⟩
    simp [Rod.join,piece,scan_clip]
  | node k hk q ih =>
    obtain ⟨c,hc⟩ := ih
    let f (z : Fin k × Fin q.size) := strut p (q.join b) hk z.1 * c z.2
    rw [Rod.size]
    refine ⟨fun i => f (finProdFinEquiv.symm i),fun x => ?_⟩
    rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type,Rod.join,scan]
    refine sum_congr rfl fun i _ => ?_
    rw [hc,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have he : b.size*q.size = (q.join b).size := by rw [Rod.join_size,mul_comm]
    have hle : b.size*j.val+b.size ≤ (q.join b).size := (multiple j.isLt).trans_eq he
    have hi : (q.join b).size*i.val+b.size*j.val = b.size*(j.val+q.size*i.val) := by
      rw [mul_add,← mul_assoc,he,add_comm]
    simp only [piece,f,clip_clip x hle,Equiv.symm_apply_apply,finProdFinEquiv_apply_val,hi,mul_assoc]

def conjugate (q b : Rod) (j : ℕ) (x : Tape p) : Sky p :=
  orbit p (b.size*j) (scan (q.join b) x)

lemma independent (q b : Rod) (w : Fin q.size → Sky p)
    (h : ∀ t : Tape p, ∑ i, w i * conjugate q b i.val t = 0) : w = 0 := by
  have he : b.size*q.size = (q.join b).size := by rw [Rod.join_size,mul_comm]
  apply moore b.pos he (q.join b).pos
  intro t
  obtain ⟨x,-,hx⟩ := scan_onto (q.join b) (read_mem (q.join b).size t)
  rw [← hx]
  exact h x

theorem transfer (q b : Rod) {T : Type} (x : T → Tape p)
    (V : Submodule (Sky p) (T → Sky p)) :
    (∀ i : Fin q.size, (fun t => piece b i.val (x t)) ∈ V) ↔
      (∀ j : Fin q.size, (fun t => conjugate q b j.val (x t)) ∈ V) := by
  obtain ⟨c,hc⟩ := expansion p q b
  let a (j i : Fin q.size) := orbit p (b.size*j.val) (c i)
  have eq (j : Fin q.size) (y : Tape p) :
      conjugate q b j.val y = ∑ i, a j i * piece b i.val y := by
    rw [conjugate,hc,map_sum]
    refine sum_congr rfl fun i _ => ?_
    have h := in_cell.mp (cell_grow (dvd_mul_right b.size j.val) (piece_mem b i.val y))
    rw [map_mul,h]
  have eq' (w : Fin q.size → Sky p) (y : Tape p) :
      ∑ j, w j * conjugate q b j.val y =
      ∑ i, (Fintype.linearCombination (Sky p) a w) i * piece b i.val y := by
    simp_rw [eq,mul_sum,← mul_assoc]
    rw [sum_comm]
    simp [Fintype.linearCombination_apply,Finset.sum_apply,Finset.sum_mul]
  constructor
  · intro h j
    have hh : (fun t => conjugate q b j.val (x t)) =
        ∑ i : Fin q.size, a j i • (fun t => piece b i.val (x t)) := by
      ext t
      simp only [eq,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [hh]
    exact V.sum_mem fun i _ => V.smul_mem _ (h i)
  · intro h i
    have hs : Function.Surjective ⇑(Fintype.linearCombination (Sky p) a) := by
      apply LinearMap.surjective_of_injective
      rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
      intro w hw
      apply independent q b w
      intro t
      rw [eq',hw]
      simp
    obtain ⟨w,hw⟩ := hs (Pi.single i 1)
    have hh : (fun t => piece b i.val (x t)) =
        ∑ j : Fin q.size, w j • (fun t => conjugate q b j.val (x t)) := by
      ext t
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,eq',hw]
      simp [Pi.single_apply]
    rw [hh]
    exact V.sum_mem fun j _ => V.smul_mem _ (h j)

end Erdos749.Cedar
