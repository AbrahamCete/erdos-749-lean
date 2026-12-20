import Erdos749.JettyLoad

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}
variable {L Q C : ℕ} {u v : Bool} {P : Shell n k} {R : Shell l j}
variable {U V : Word n} {Y : Finset ℕ}

variable {K : ℕ → ℕ}
variable {F : Fleet K} {z : Word n}

def base (n b : ℕ) := (lane n).b - (b + pitch n)
def depth (n b : ℕ) := (lane n).b - base n b

abbrev Shape (n b : ℕ) := Word (depth n b)
abbrev Focus (n b : ℕ) := Word (lane n).width × Shape n b

def mask (n b : ℕ) (x : ℕ) : Shape n b := Splice.cut (base n b) (lane n).b x
def focus (n b : ℕ) (x : ℕ) : Focus n b := ((lane n).front x,mask n b x)
def key (n b : ℕ) (p : Shape n b) := 4^(base n b)*p.val

def distinct (F : Fleet K) (n a b : ℕ) (p : Shape n b) := pool F n a b (key n b p)

lemma depth_le (n b : ℕ) : depth n b ≤ b + pitch n := by unfold depth base;omega

lemma originals (h : Mature l) (hl : l ∈ indices n a b) :
    base n b ≤ (lane l).b := by
  obtain ⟨hl,_,he⟩ := index_mem.mp hl
  have := strip_gap h.started hl.2.le
  unfold base
  omega

lemma mask_step (hl : l ∈ indices n a b) (h : Mature l) (V : Word n) :
    Splice.cut (lane l).b (lane n).b V.val =
      Splice.cut (lane l).b (lane n).b (key n b (mask n b V.val)) :=
  subcut (originals h hl) (high_mono (index_mem.mp hl).1.2.le)
    le_rfl (cut_full _ _ _).symm

lemma distinct_mem (hn : Mature n) (hF : earlier L F n)
    (hy : Appears F n a b y) (hv : agrees u V y) :
    (lane n).front y ∈ distinct F n a b (mask n b V.val) := by
  obtain ⟨l,hl,hr⟩ := hy
  have hh := (index_mem.mp hl).1
  have h := ((hF l hh.2).opened (mem_shell.mp hr).2).ready
  have hg := viable_step hh hn hv (mask_step hl h V)
  exact mem_biUnion.mpr ⟨l,hl,mem_image.mpr ⟨y,mem_filter.mpr ⟨hr,hg⟩,rfl⟩⟩

lemma distinct_card (hn : Mature n) (hF : earlier L F n)
    (a b : ℕ) (p : Shape n b) :
    (distinct F n a b p).card ≤ 272*L*purse n^3 * 2^((lane n).width-a) :=
  pool_size hn hF _ _ _

def options (F : Fleet K) (n a b : ℕ) :=
  univ.image (distinct F n a b)

lemma offered (F : Fleet K) (n a b : ℕ) (p : Shape n b) :
    distinct F n a b p ∈ options F n a b :=
  mem_image.mpr ⟨_,mem_univ _,rfl⟩

lemma options_size (F : Fleet K) (n a b : ℕ) :
    (options F n a b).card ≤ 4^(depth n b) :=
  card_image_le.trans (card_univ.trans (word_card _)).le

end Erdos749.Jetty
