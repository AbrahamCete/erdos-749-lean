import Erdos749.LagoonBlock

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Lagoon
open Trellis (Bound mixed mem_meet meet)
open Coral
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q T R M N : ℕ}

open Reef
variable {X Y U : Finset ℕ} {F : Finset (ZMod N)}

lemma block_found (hy : Sits N Y) :
    found X (stack N Y U) t ⊆ block N X U (t/N) := by
  intro x hx
  obtain ⟨hl,y,hy',rfl⟩ := mem_found.mp hx
  obtain ⟨z,hz,u,hu,rfl⟩ := stack_mem.mp hy'
  refine mem_filter.mpr ⟨hl,mem_biUnion.mpr ⟨u,hu,?_⟩⟩
  have hh := stacked hy (x+z) X x (mem_found.mpr ⟨hl,z,hz,rfl⟩)
  rwa [← add_assoc,Nat.add_mul_div_left _ _ ((Nat.zero_le _).trans_lt (hy _ hz)),
    Nat.add_sub_cancel]

lemma seen (hy : Sits N Y) (hF : ∀ i ∈ Y, (↑i : ZMod N) ∈ F) :
    (found X (stack N Y U) t).image (fun x : ℕ => (↑x : ZMod N)) ⊆
      meet (view N X U (t/N)) F (↑t) := by
  intro a ha
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  refine mem_meet.mpr ⟨mem_image_of_mem _ (block_found hy hx),?_⟩
  obtain ⟨_,y,hy,rfl⟩ := mem_found.mp hx
  obtain ⟨z,hz,u,_,rfl⟩ := stack_mem.mp hy
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,add_zero,add_sub_cancel_left]
  exact hF z hz

lemma lift_lanes [NeZero N] (hx : Level R X B) (hn : R ∣ N) :
    Lanes (fun x : ℕ => (↑x : ZMod N)) X B := by
  intro t
  apply le_trans _ (hx.1 (t.val % R))
  apply card_le_card
  intro x h
  obtain ⟨ha,hb⟩ := mem_row.mp h
  exact mem_row.mpr ⟨ha,show x ≡ t.val [MOD R] from Nat.ModEq.of_dvd hn
    ((ZMod.natCast_eq_natCast_iff ..).mp (by rwa [ZMod.natCast_zmod_val]))⟩

lemma screen [NeZero N] (hx : Level R X B) (hn : R ∣ N)
    (hy : Sits N Y) (hF : ∀ i ∈ Y, (↑i : ZMod N) ∈ F) :
    (found X (stack N Y U) t).card ≤ mixed (view N X U (t/N)) F (↑t) * B := by
  exact ((lift_lanes hx hn).band (filter_subset _ _)).trans
    (Nat.mul_le_mul_right _ (card_le_card (seen hy hF)))

lemma unwrap (hp : Sits N X) (hq : Sits N Y) (t : ℕ) :
    (receipts N X Y t).card ≤ (found X Y (t%N)).card + (found X Y (t%N+N)).card := by
  let I := ({t%N,t%N+N} : Finset ℕ)
  let A (z : ℕ) := (found X Y z).image (fun x => (x,z-x))
  refine le_trans (b := (I.biUnion A).card) (card_le_card ?_) ?_
  · intro w hw
    obtain ⟨⟨hx,hy⟩,he⟩ := receipts_mem.mp hw
    refine mem_biUnion.mpr ⟨w.1+w.2,?_,mem_image.mpr
      ⟨w.1,mem_found.mpr ⟨hx,w.2,hy,rfl⟩,by simp⟩⟩
    unfold I
    rw [show t%N = (w.1+w.2)%N from he.symm]
    have hn := (Nat.zero_le _).trans_lt (hp _ hx)
    have hh := Nat.mod_add_div (w.1+w.2) N
    have hu : (w.1+w.2)/N < 2 := (Nat.div_lt_iff_lt_mul hn).mpr (by
      have := hp _ hx;have := hq _ hy;omega)
    generalize (w.1+w.2)/N = q at hh hu
    rcases (show q = 0 ∨ q = 1 by omega) with hz|hz
    · rw [hz,mul_zero,add_zero] at hh
      exact mem_insert.mpr (.inl hh.symm)
    · rw [hz,mul_one] at hh
      exact mem_insert_of_mem (mem_singleton.mpr hh.symm)
  unfold I
  rw [show ({t%N,t%N+N} : Finset ℕ).biUnion A = A (t%N) ∪ A (t%N+N) by
    ext z; simp]
  exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

lemma quiet (hp : Sits N X) (hq : Sits N Y) (h : ∀ t, (found X Y t).card ≤ B) :
    Calm N X Y (2*B) := by
  intro t
  rw [two_mul]
  exact (unwrap hp hq t).trans (Nat.add_le_add (h _) (h _))

end Erdos749.Lagoon
