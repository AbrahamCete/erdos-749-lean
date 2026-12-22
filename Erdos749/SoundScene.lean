import Erdos749.SoundRates

/-! A complete one-sided estimate, against every earlier width in this
arc, for a single prescribed larger level. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Polynomial
variable {e h p q t u v w a b : ℕ}
variable {B C D : Base e}
variable {W : High} {R i j l : ℕ} {S : WordSet (Tags e)}
variable {V V' : Key e R} {A : Finset (ZMod R)} {σ τ : ℕ → ZMod R}
    {x y z c n k m u' w' : ℕ}

namespace Production
variable {P : Production e R c}


def prior (P : Production e R c) (i v : ℕ) :=
  ((P.row i).levels.filter (· ≤ v)).biUnion (P.scene i)

def back (P : Production e R c) (i : ℕ) := (range i).biUnion P.block

lemma interior (h : mature e c) (hi : i < P.N) (hv : v ∈ (P.row i).levels) (t : ℕ) :
    Costs (PairAt (P.scene i v) (P.prior i v) t) (localCap e) := by
  let V := P.row i
  have hh := P.draw i hi
  have hs := Key.slot hv
  have hp := Key.partial_bill hh P.ballast.cap hs.high (P.F i) (v-V.h) t
  apply Costs.weaken _ (inside_cost V.start h)
  by_cases hu : v < V.h
  · apply Costs.weaken _ (Nat.le_add_right ..)
    apply hp.restrict
    rintro x ⟨hx,y,hy,ht⟩
    obtain ⟨u,hu',hy⟩ := mem_biUnion.mp hy
    have hu' := (mem_filter.mp hu').2
    have hb : u < V.h := hu'.trans_lt hu
    change y ∈ V.stage _ _ _ u at hy
    rw [Key.stage,min_eq_left hb.le,Nat.sub_eq_zero_of_le hb.le] at hy
    have ht' : u < min V.h (min v V.h+1) := by omega
    exact ⟨hx,y,mem_biUnion.mpr ⟨u,mem_range.mpr ht',hy⟩,ht⟩
  have hf := Key.full_bill hh P.ballast.cap hs.short (P.F i) t
  apply (hp.add hf).restrict
  rintro x ⟨hx,y,hy,ht⟩
  obtain ⟨u,hu',hy⟩ := mem_biUnion.mp hy
  have hu' := (mem_filter.mp hu').2
  change y ∈ V.stage _ _ _ u at hy
  by_cases hb : u < V.h
  · left
    rw [Key.stage,min_eq_left hb.le,Nat.sub_eq_zero_of_le hb.le] at hy
    have ht' : u < min V.h (min v V.h+1) := by omega
    exact ⟨hx,y,mem_biUnion.mpr ⟨u,mem_range.mpr ht',hy⟩,ht⟩
  · right
    change x ∈ V.stage _ _ _ v at hx
    rw [Key.stage,min_eq_right (not_lt.mp hu)] at hx
    rw [Key.stage,min_eq_right (not_lt.mp hb)] at hy
    exact ⟨hx,y,mem_biUnion.mpr ⟨u-V.h,mem_range.mpr (Nat.lt_succ_of_le (Nat.sub_le_sub_right hu' V.h)),hy⟩,ht⟩

lemma lag_far (hij : i+1 < j) (hj : j < P.N) :
    2^(505*e) ≤ (P.row i).lag (P.row j) := by
  have hh := P.G.climb (i:=i+1) hij.le hj.le
  have ht := Nat.le_mul_of_pos_left (2^(505*e)) (show 0 < j-(i+1) by omega)
  rw [row,P.gate.row_ok hj,P.gate.row_ok (by change i < P.N; omega : i < P.G.N)]
  change 2^(505*e) ≤ (P.G.B j).height - (P.G.B (i+1)).height
  omega

lemma distant (h : mature e c) (hij : i+1 < j) (hj : j < P.N)
    (hv : v ∈ (P.row j).levels) (t : ℕ) :
    Costs (PairAt (P.scene j v) (P.block i) t) (farCap e) := by
  have hu : i < j := by omega
  have hd := lag_far hij hj
  have hn := lt_of_lt_of_le (Nat.two_pow_pos _) hd
  have hh := P.paid j hj i hu _ _ (Key.slot hv) t
  have hw : (P.row i).levels = (P.row i).oldRows (P.row j) := by
    rw [Key.levels,Key.oldRows,ite_eq_right hn.ne']
  rw [block,hw]
  exact hh.weaken (far_cost h _ _ hd)

lemma close (h : mature e c) (hi : i+1 < P.N)
    (hv : v ∈ (P.row (i+1)).levels) (t : ℕ) :
    Costs (PairAt (P.scene (i+1) v) (P.block i) t) (nearCap e + localCap e) := by
  have hu : i < i+1 := Nat.lt_succ_self _
  have g := P.paid _ hi i hu _ _ (Key.slot hv) t
  have h₁ := g.weaken (near_cost h _ _)
  have h₂ := (Key.neighbor (P.draw _ (hu.trans hi)) (P.draw _ hi) P.ballast.cap
    (P.adjacent hi) (Key.slot hv) (P.F i) (P.F (i+1)) t).weaken (neighbor_cost P.G.start h)
  apply (h₁.add h₂).restrict
  rintro x ⟨hx,y,hy,ht⟩
  obtain ⟨u,hu',hy⟩ := mem_biUnion.mp hy
  obtain ⟨hl,hh⟩ := mem_Ico.mp hu'
  by_cases hb : u < (P.row i).h
  · left
    refine ⟨hx,y,mem_biUnion.mpr ⟨u,mem_Ico.mpr ⟨hl,hb.trans_le (Nat.le_add_right ..)⟩,hy⟩,ht⟩
  · right
    rw [scene,Key.stage,min_eq_right (not_lt.mp hb)] at hy
    exact ⟨hx,y,mem_biUnion.mpr ⟨u-(P.row i).h,mem_range.mpr (by omega),hy⟩,ht⟩

end Production

namespace Production
variable {P : Production e R c}

def Past (P : Production e R c) (i v : ℕ) := P.prior i v ∪ P.back i

lemma distant_all (h : mature e c) (hi : i < P.N) (hv : v ∈ (P.row i).levels)
    (t : ℕ) :
    Costs (PairAt (P.scene i v) (P.back (i-1)) t) (P.N*farCap e) := by
  refine Costs.weaken (Costs.uniform (range (i-1))
    (fun j => PairAt (P.scene i v) (P.block j) t) ?_ ?_)
    (Nat.mul_le_mul_right _ ((card_range _).le.trans (by omega : i-1 ≤ P.N)))
  · rintro x ⟨hx,y,hy,ht⟩
    obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
    exact ⟨j,hj,hx,y,hy,ht⟩
  · intro j hj
    have := mem_range.mp hj
    exact distant h (by omega) hi hv t

lemma preceding_all (h : mature e c) (hi : i < P.N) (hv : v ∈ (P.row i).levels)
    (t : ℕ) :
    Costs (fun x => ∃ j, j+1=i ∧ PairAt (P.scene i v) (P.block j) t x)
      (nearCap e + localCap e) := by
  cases i with
  | zero =>
    intro T hT
    have : T = ∅ := eq_empty_of_forall_notMem fun x hx => by
      obtain ⟨j,hj,_⟩ := hT x hx
      omega
    simp [this]
  | succ i =>
    apply (close h hi hv t).restrict
    rintro x ⟨j,hj,hx⟩
    rwa [Nat.succ.inj hj] at hx

theorem with_past (h : mature e c) (hi : i < P.N) (hv : v ∈ (P.row i).levels)
    (t : ℕ) :
    Costs (PairAt (P.scene i v) (P.Past i v) t) (sceneCap e) := by
  have hh := ((interior h hi hv t).add (preceding_all h hi hv t)).add (distant_all h hi hv t)
  apply (hh.weaken (accumulated P.G.start P.G.steps)).restrict
  rintro x ⟨hx,y,hy,ht⟩
  rcases mem_union.mp hy with hy|hy
  · exact Or.inl (Or.inl ⟨hx,y,hy,ht⟩)
  obtain ⟨j,hj,hy⟩ := mem_biUnion.mp hy
  have := mem_range.mp hj
  by_cases he : j+1=i
  · exact Or.inl (Or.inr ⟨j,he,hx,y,hy,ht⟩)
  exact Or.inr ⟨hx,y,mem_biUnion.mpr ⟨j,mem_range.mpr (by omega),hy⟩,ht⟩

end Production

end Erdos749.Sound
