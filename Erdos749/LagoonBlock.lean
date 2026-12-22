import Erdos749.LagoonAnchor

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Lagoon
open Trellis (Bound mixed mem_meet meet)
open Coral
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q T R M N : ℕ}

open Reef
variable {X Y U : Finset ℕ}

def found (X Y : Finset ℕ) (t : ℕ) :=
  X.filter fun x => ∃ y ∈ Y, x+y = t

lemma mem_found {x : ℕ} : x ∈ found X Y t ↔ x ∈ X ∧ ∃ y ∈ Y, x+y=t := mem_filter

lemma transpose (X Y : Finset ℕ) (t : ℕ) :
    (found X Y t).card = (found Y X t).card := by
  suffices hh : ∀ X Y, (found X Y t).card ≤ (found Y X t).card from
    le_antisymm (hh X Y) (hh Y X)
  intro X Y
  apply card_le_card_of_injOn (fun x => t-x)
  · intro x hx
    obtain ⟨hx',y,hy,rfl⟩ := mem_found.mp hx
    change x+y-x ∈ found Y X (x+y)
    exact mem_found.mpr ⟨by rwa [Nat.add_sub_cancel_left],x,hx',by omega⟩
  intro x hx y hy he
  obtain ⟨_,u,_,hu⟩ := mem_found.mp hx
  obtain ⟨_,v,_,hv⟩ := mem_found.mp hy
  dsimp only at he
  omega

lemma stacked (h : Sits R Y) (t : ℕ) (X : Finset ℕ) (x : ℕ) (hx : x ∈ found X Y t) :
    x/R ∈ ({t/R,t/R-1} : Finset ℕ) := by
  obtain ⟨-,y,hy,rfl⟩ := mem_found.mp hx
  have hr := Nat.lt_of_le_of_lt (Nat.zero_le _) (h _ hy)
  have he := (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_self (x/R))
  have hl := Nat.div_le_div_right (Nat.le_add_right x y) (c := R)
  have hb : (x+y)/R < x/R + 2 := by
    rw [Nat.div_lt_iff_lt_mul hr,Nat.add_mul,Nat.two_mul]
    rw [Nat.succ_mul] at he
    have := h _ hy
    omega
  rw [mem_insert,mem_singleton]
  generalize x/R = a at hl hb ⊢
  generalize (x+y)/R = b at hl hb ⊢
  omega

lemma short (h : Sits R Y) (hx : Level R X B) (t : ℕ) :
    (found X Y t).card ≤ 2*B := by
  have hsub : (found X Y t).image (· / R) ⊆ ({t/R,t/R-1} : Finset ℕ) :=
    image_subset_iff.mpr (stacked h _ _)
  exact (hx.2.band (filter_subset _ _)).trans
    (Nat.mul_le_mul_right _ ((card_le_card hsub).trans card_le_two))

def tally (U : Finset ℕ) (j : ℕ) :=
  U.biUnion fun u => ({j-u,j-u-1} : Finset ℕ)

def block (N : ℕ) (X U : Finset ℕ) (j : ℕ) :=
  X.filter fun x => x/N ∈ tally U j

def view (N : ℕ) (X U : Finset ℕ) (j : ℕ) :=
  (block N X U j).image (fun x : ℕ => (↑x : ZMod N))

lemma tally_size (U : Finset ℕ) : (tally U j).card ≤ U.card*2 :=
  card_biUnion_le_card_mul _ _ _ (fun _ _ => card_le_two)

lemma split_level (h : Level R X B) (hn : N=R*v) (hv : 0 < v) :
    Lanes (fun x => x/N) X (v*B) := by
  subst N
  intro z
  let G := row (fun x : ℕ => x/(R*v)) X z
  apply (h.2.band (show G ⊆ X from row_subset)).trans
  apply Nat.mul_le_mul_right
  have he : G.image (· / R) ⊆ (range v).image (fun i => i + v*z) := by
    intro x hx
    obtain ⟨x,hg,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨x/R%v,mem_range.mpr (Nat.mod_lt _ hv),?_⟩
    have h' : x/(R*v)=z := (mem_row.mp hg).2
    rw [← h',← Nat.div_div_eq_div_mul,Nat.mod_add_div]
  exact (card_le_card he).trans (card_image_le.trans (card_range _).le)

lemma view_size (h : Level R X B) (hn : N=R*v) (hv : 0 < v) :
    (view N X U j).card ≤ U.card*2*(v*B) := by
  have he : (block N X U j).image (fun x => x/N) ⊆ tally U j :=
    image_subset_iff.mpr fun _ hx => (mem_filter.mp hx).2
  exact card_image_le.trans (((split_level h hn hv).band (filter_subset ..)).trans
    (Nat.mul_le_mul_right _ ((card_le_card he).trans (tally_size _))))

end Erdos749.Lagoon
