import Erdos749.CanopyPattern

open Finset Real Filter AdditiveCombinatorics Erdos749.Orchard
open scoped Classical Topology
noncomputable section
namespace Erdos749.Canopy

variable {c : Config} {S T : Shell c} {d b a i j k m n r s : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t z : Tape p}
variable {f f' : Table p} {J : Finset ℕ}
variable {U : Finset (Tape p)} {B : Finset (Address p)} {V : Finset (Table p)}
variable {r₀ : Pattern p}

def stock (B : Finset (Address p)) := tables B (univ : Finset (ZMod p))
def Loaded (B : Finset (Address p)) (S : Shell c) :=
  ∀ j ∈ S.active, ∀ x : Tape p, S.cells j x ⊆ B

structure Input (T S : Shell c) (s : ℕ) (U : Finset (Tape p)) : Prop where
  mem : U ⊆ words p T.n
  same : Fixed U (clip 0 (anchor T S s))

lemma Loaded.covers (h : Far T S s) (hT : Loaded B T) (hS : Loaded B S) :
    updates T S s r₀ t x ⊆ B := by
  intro q hq
  rcases mem_union.mp hq with hq | hq
  · exact hS s h.live _ hq
  · obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp hq
    exact hT j (fine_iff.mp (blue_iff.mp hj).1).1 _ hj'

lemma Pass.prescribed (h : Far T S s) (hx : Pass T S s g t z x f) (hy : Pass T S s g t z x f')
    {q : Address p} (hq : q ∈ updates T S s r₀ t x) : f q = f' q := by
  obtain ⟨r,i⟩ := q
  rcases mem_union.mp hq with hq | hq
  · obtain ⟨hr, hi⟩ := Shell.cells_iff.mp hq
    change r = _ at hr
    subst r
    exact hx.new_upper hy hi
  · obtain ⟨j, hj, hj'⟩ := mem_biUnion.mp hq
    obtain ⟨hr, hi⟩ := Shell.cells_iff.mp hj'
    change r = _ at hr
    subst r
    exact hx.new_lower h hy (blue_iff.mp hj).1 hi

lemma Pass.protect (h : Far T S s) (hy : Pass T S s g t z y f)
    (he : pattern T s Y x = r₀) (hY : y ∈ Y)
    (hn : S.row s (t-x) ≠ S.row s (t-y))
    (hf : ∀ q ∉ updates T S s r₀ t x, f q = f' q) : Pass T S s g t z y f' := by
  have ht := h.lt
  constructor
  · intro i ha hi
    have hh := hy.low _ ha hi
    have hu : T.shift (fine T s) f y i = T.shift (fine T s) f' y i := by
      apply Shell.shift_same
      intro j _ _
      apply hf
      intro hp
      rcases mem_union.mp hp with hp | hp
      · have : T.n = S.n := congrArg Prod.fst (Shell.cells_iff.mp hp).1
        omega
      obtain ⟨k, hk, hk'⟩ := mem_biUnion.mp hp
      have hh' : T.row j y = T.row k x := (Shell.cells_iff.mp hk').1
      have eq : j = k := congrArg (fun r => r.2.1) hh'
      subst k
      exact blue_new he hk hY hh'.symm
    rw [middle, Pi.add_apply, ← hu]
    exact hh
  · intro i hi
    have hh := hy.high i hi
    have hu : f (S.row s (t-y),i) = f' (S.row s (t-y),i) := by
      apply hf
      intro hp
      rcases mem_union.mp hp with hp | hp
      · exact hn (Shell.cells_iff.mp hp).1.symm
      obtain ⟨_, -, hk'⟩ := mem_biUnion.mp hp
      have : S.n = T.n := congrArg Prod.fst (Shell.cells_iff.mp hk').1
      omega
    rwa [upper, hu] at hh

/-- Each new hit with f fresh lower positions costs exactly s+f
coordinates in the independent table, conditioned on an arbitrary history. -/
theorem resample (h : Far T S s) (hT : Loaded B T) (hS : Loaded B S)
    (hu : Input T S s U) (hy : Y ⊆ U) (hx : x ∈ U \ Y) (he : pattern T s Y x = r₀)
    (g : ℕ → ZMod p) (t z : Tape p) :
    (past (stock B) (Pass T S s g t z) (insert x Y)).card *
        p ^ (s + (vacant T s r₀).card) ≤
      (past (stock B) (Pass T S s g t z) Y).card := by
  rw [← updated h r₀ t x]
  have hh : (univ : Finset (ZMod p)).card = p := by simp
  have hh' := reset (S := updates T S s r₀ t x) (R := (univ : Finset (ZMod p)))
    (E := past (stock B) (Pass T S s g t z) (insert x Y))
    (F := past (stock B) (Pass T S s g t z) Y)
    (filter_subset _ _) (Loaded.covers h hT hS)
  rw [hh] at hh'
  apply hh'
  · intro f hf f' hf' _ hq
    exact Pass.prescribed h ((in_past.mp hf).2 _ (mem_insert_self _ _))
      ((in_past.mp hf').2 _ (mem_insert_self _ _)) hq
  · intro f hf f' hf' hh
    refine in_past.mpr ⟨hf', ?_⟩
    intro y hY
    have hu' := (mem_sdiff.mp hx).1
    have hn : x ≠ y := by rintro rfl; exact (mem_sdiff.mp hx).2 hY
    exact ((in_past.mp hf).2 _ (mem_insert_of_mem hY)).protect h he hY (fun eq =>
      hn (h.inj (hu.mem hu') (hu.mem (hy hY)) (hu.same _ hu' _ (hy hY)) eq)) hh

end Erdos749.Canopy
