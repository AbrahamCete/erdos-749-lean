import Erdos749.ReefFlame
import Erdos749.ReefExchange

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {X Y S T : Finset ℕ}
def Halo (R : ℕ) (X Y : Finset ℕ) (L : ℕ) :=
  ∃ A : Finset (ZMod R), A.card ≤ L ∧ residues R Y ⊆ residues R X + A

lemma Halo.refl (X : Finset ℕ) (hl : 1 ≤ L) : Halo R X X L := by
  refine ⟨{0},by simpa using hl,?_⟩
  rw [show ({0} : Finset (ZMod R)) = 0 from rfl,add_zero]

lemma Halo.contact [NeZero R] (hx : Halo R X S L) (hy : Halo R Y T M)
    (hs : Sits R S) (ht : Sits R T) (h : Calm R X Y B) :
    Calm R S T (L*(M*B)) := by
  obtain ⟨U,hu,hx⟩ := hx
  obtain ⟨V,hv,hy⟩ := hy
  have hh : Bound (residues R Y + V) (residues R X) (M*B) :=
    enlarge_mixed h.swap.cast hv
  have h' : Bound (residues R X) (residues R Y + V) (M*B) :=
    fun z => by rw [Harbor.mixed_symm];exact hh z
  apply cast_calm hs ht
  intro t
  apply le_trans _ (enlarge_mixed h' hu t)
  apply card_le_card
  intro x hm
  obtain ⟨ha,hb⟩ := mem_meet.mp hm
  exact mem_meet.mpr ⟨hx ha,hy hb⟩

lemma Halo.over (R : ℕ) [NeZero M] (h : Halo M X Y L) (T : Finset ℕ) :
    Halo (R*M) (stack R T X) (stack R T Y) L := by
  obtain ⟨A,ha,hh⟩ := h
  let f (z : ZMod M) := (↑(R*z.val) : ZMod (R*M))
  refine ⟨A.image f,card_image_le.trans ha,?_⟩
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨t,ht,u,hu,rfl⟩ := stack_mem.mp hy
  obtain ⟨x,hx,a,ha',he⟩ := mem_add.mp (hh (mem_image_of_mem _ hu))
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
  have he' : v+a.val ≡ u [MOD M] := (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using he)
  refine mem_add.mpr ⟨_,mem_image_of_mem _ (stack_mem.mpr ⟨t,ht,v,hv,rfl⟩),
    f a,mem_image_of_mem _ ha',?_⟩
  have he'' := (he'.mul_left' R).add_left t
  rw [mul_add,← add_assoc] at he''
  exact (by rw [show f a = ↑(R*a.val) from rfl,← Nat.cast_add]
            exact (ZMod.natCast_eq_natCast_iff ..).mpr he'')

structure Blown (R B : ℕ) (X : Finset ℕ) (Y : ℕ → Finset ℕ) : Prop where
  start : Y 0 = X
  nested : Monotone Y
  sits : ∀ s, Sits R (Y s)
  dense : ∀ s, Dense R (Y s) s
  near : ∀ s, Halo R X (Y s) (shifts (B*B) s)

theorem inflate (h : Sound R X B) (hs : Sits R X) : ∃ Y, Blown R B X Y := by
  let _ : NeZero R := ⟨h.positive.ne'⟩
  obtain ⟨U,hu,hU⟩ := shine h.influx
  refine ⟨fun s => repsNat (residues R X + U s),?_,?_,fun _ => repsNat_sits _,?_,?_⟩
  · have hh : U 0 = {0} := eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (hU 0).start) (by simpa [shifts] using (hU 0).size) |>.symm
    rw [hh,show ({0} : Finset (ZMod R)) = 0 from rfl,add_zero,res_lift hs]
  · intro s t hst
    exact image_mono _ (Finset.add_subset_add_left (hu hst))
  · intro s i hi
    rw [←res_down hi,res_val,← drop_add hi,add_add_add_comm]
    apply drop_density hi
    have H := (hU s).double
    rw [openSet,card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card,add_assoc] at H
    exact H
  · intro s
    exact ⟨U s,(hU s).size,by rw [res_val]⟩

end Erdos749.Reef
