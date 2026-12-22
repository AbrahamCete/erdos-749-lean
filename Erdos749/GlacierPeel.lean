import Erdos749.GlacierSeparation

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Glacier
open Width Packets Torrent

variable {a b c d e h i j k l m n p q r s t u v w x y z C D U V X Y K L M N R T W H : ℕ}
variable {A : Set ℕ} {F G S : Finset ℕ} {B δ η : ℝ}

/-!
Peeling by displacement, not by point. A deleted displacement pays at
most K hits to cover every clique lost at the instant of deletion. The
surviving system can be followed arbitrarily far, not just for a fixed
number of rounds.
-/

abbrev Families := Finset (Finset ℕ)
abbrev ListAt := ℕ → Finset ℕ

def step (x y : ℕ) := x-y + (y-x)

def window (F S : Finset ℕ) (i : ℕ) :=
  F.filter fun x => ∃ a ∈ S, x+a=i

def banned (veto : ListAt) (x y : ℕ) := x=y ∨ min x y ∈ veto (step x y)

lemma banned_symm (veto : ListAt) (x y : ℕ) (h : banned veto x y) : banned veto y x := by
  rwa [banned,step, add_comm, min_comm, eq_comm, ← show banned veto x y =
    (x = y ∨ min x y ∈ veto (x-y + (y-x))) from rfl]

def Pattern (F S : Finset ℕ) (good : Finset ℕ → Prop) (s : ℕ)
    (veto : ListAt) (P : Finset ℕ) :=
  (∃ i ∈ pairSum F S, P ⊆ window F S i) ∧ good P ∧ P.card = s+1 ∧ FreeOf (banned veto) P

def uses (P : Finset ℕ) (d x : ℕ) := x ∈ P ∧ x+d ∈ P

def stock (F : Finset ℕ) (C : Families) (d : ℕ) :=
  F.filter fun x => ∃ P ∈ C, uses P d x

def misses (D P : Finset ℕ) := ∀ x ∈ P, ∀ y ∈ P, x ≠ y → step x y ∉ D

def keep (C : Families) (D : Finset ℕ) := C.filter (misses D)

def toll (C : Families) (K : ℕ) (D : Finset ℕ) :=
  ∃ tax : ListAt, (∀ d, (tax d).card ≤ K) ∧
    ∀ P ∈ C, ¬ misses D P → ∃ x ∈ P, ∃ y ∈ P, x ≠ y ∧
      step x y ∈ D ∧ min x y ∈ tax (step x y)

def Deep (F : Finset ℕ) (C : Families) (K : ℕ) :=
  ∀ P ∈ C, ∀ x ∈ P, ∀ y ∈ P, x ≠ y → K < (stock F C (step x y)).card

variable {C₀ : Families} {D₀ : Finset ℕ}

lemma road (hx : x ∈ F) (hy : y ∈ F) : uses F (step x y) (min x y) := by
  constructor
  · rcases min_choice x y with h|h <;> rwa [h]
  · rw [show min x y + step x y = max x y by unfold step; omega]
    rcases max_choice x y with h|h <;> rwa [h]

lemma toll_add (hc : ∀ P ∈ C₀, P ⊆ F) (h : toll C₀ K D₀)
    (he : d ∉ D₀) (hk : (stock F (keep C₀ D₀) d).card ≤ K) :
    toll C₀ K (insert d D₀) := by
  obtain ⟨tax,ht,hh⟩ := h
  refine ⟨fun a => if a=d then stock F (keep C₀ D₀) a else tax a,
    fun a => by dsimp only; split <;> first | subst a; exact hk | apply ht, fun P hp hn => ?_⟩
  by_cases hm : misses D₀ P
  · unfold misses at hn
    push Not at hn
    obtain ⟨x,hx,y,hy,hxy,hd⟩ := hn
    have hu := (mem_insert.mp hd).resolve_right (hm _ hx _ hy hxy)
    refine ⟨x,hx,y,hy,hxy,hd,?_⟩
    simp only [ite_eq_left hu]
    exact mem_filter.mpr ⟨hc P hp (road hx hy).1,P,mem_filter.mpr ⟨hp,hm⟩,road hx hy⟩
  · obtain ⟨x,hx,y,hy,hxy,hd,he'⟩ := hh P hp hm
    exact ⟨x,hx,y,hy,hxy,mem_insert_of_mem hd,by simpa only [ite_eq_right (show step x y ≠ d by rintro rfl; contradiction)]⟩

theorem peel (hc : ∀ P ∈ C₀, P ⊆ F) (K : ℕ) :
    ∃ D, toll C₀ K D ∧ Deep F (keep C₀ D) K := by
  let ground := (pairs F).image fun p => step p.1 p.2
  let pool := ground.powerset.filter (toll C₀ K)
  have he : ∅ ∈ pool := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    fun _ => ∅,by simp,by simp [misses]⟩
  obtain ⟨D,hD,hmax⟩ := pool.exists_max_image card ⟨_,he⟩
  obtain ⟨hd,ht⟩ := mem_filter.mp hD
  refine ⟨D,ht,?_⟩
  intro P hp x hx y hy hn
  by_contra! h
  have hh := mem_filter.mp hp
  have hv := hc _ hh.1
  have hu : step x y ∈ ground := mem_image.mpr
    ⟨(x,y),mem_product.mpr ⟨hv hx,hv hy⟩,rfl⟩
  have hn' := hh.2 _ hx _ hy hn
  exact (not_le_of_gt (card_lt_card (ssubset_insert hn')))
    (hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hu (mem_powerset.mp hd)),
      toll_add hc ht hn' h⟩))

end Erdos749.Glacier
