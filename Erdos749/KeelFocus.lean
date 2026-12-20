import Erdos749.KeelLoad

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Keel
open Trellis Harbor Splice Timber Page

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


open Jetty (Ready Near indices index_mem pivot pivot_good crossing gate rung stop hops firstTilt
  laterTilt priceFactor chance charge toll levy)

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ : Mark n} {jₗ : Mark l} {Y : Finset ℕ}
open Jetty (sum_val unique_residue lift_fibre)
variable {B b₀ : ℝ} {z : Word n}
variable {W : Zone}
open Jetty (fill fill_eq)

abbrev Shape (W : Zone) := Word (W.hi-W.lo)
abbrev Focus (n : ℕ) (W : Zone) := Word (lane n).width × Shape W

def mask (W : Zone) (x : ℕ) : Shape W := Splice.cut W.lo W.hi x
def focus (n : ℕ) (W : Zone) (x : ℕ) : Focus n W := ((lane n).front x,mask W x)
def key (W : Zone) (p : Shape W) := 4^W.lo*p.val

def distinct (F : Fleet) (W : Zone) (i : Mark n) (p : Shape W) := pool F W (key W p) i

lemma mask_step (hw : Good n W) (hl : l ∈ W.members) (h : Mature l) (V : Word n) :
    Splice.cut (lane l).b W.hi V.val =
      Splice.cut (lane l).b W.hi (key W (mask W V.val)) :=
  subcut (hw.lower l hl h) (mem_Icc.mp (mem_filter.mp (hw.spots l hl h)).1).1
    le_rfl (cut_full _ _ _).symm

lemma distinct_mem (hn : Mature n) (hF : earlier L F n)
    (hw : Good n W) (hy : Appears F W y) (hv : agrees iₙ V y) :
    (lane n).front y ∈ distinct F W iₙ (mask W V.val) := by
  obtain ⟨l,hl,hr⟩ := hy
  have hh := hw.near l hl
  have h := ((hF l hh.2).opened (mem_shell.mp hr).2).ready
  have hg := viable_step hh hn hv (hw.upper l hl h) (mask_step hw hl h V)
  exact mem_biUnion.mpr ⟨l,hl,mem_image.mpr ⟨y,mem_filter.mpr ⟨hr,hg⟩,rfl⟩⟩

def options (F : Fleet) (n : ℕ) (W : Zone) :=
  univ.image fun p : Mark n × Shape W => distinct F W p.1 p.2

lemma offered (F : Fleet) (W : Zone) (i : Mark n) (p : Shape W) :
    distinct F W i p ∈ options F n W := mem_image.mpr ⟨(i,p),mem_univ _,rfl⟩

lemma options_size (F : Fleet) (n : ℕ) (W : Zone) :
    (options F n W).card ≤ 2*copies n * 4^(W.hi-W.lo) := by
  unfold options
  apply card_image_le.trans
  rw [card_univ,Fintype.card_prod,marks,word_card]

lemma options_price (h : Mature n) (hF : earlier L F n) (hw : Good n W)
    {A : Finset (Word (lane n).width)} (ha : A ∈ options F n W) :
    A.card ≤ 136*L*purse n^3 * 2^((lane n).width-W.save) := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp ha
  exact pool_size h hF hw _ _

end Erdos749.Keel
