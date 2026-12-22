import Erdos749.LagoonShade

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Lagoon
open Trellis (Bound mixed mem_meet meet)
open Coral
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q T R M N : ℕ}

variable [NeZero R]

lemma east_bound {X : Finset (Room R)} {a : Bool}
    (h : ∀ x ∈ X, east x.1 = a) (hc : Bound X X 2) :
    Bound (pad X) (pad X) 2 := by
  intro t
  rcases (meet (pad X) (pad X) t).eq_empty_or_nonempty with ht|⟨w,hw⟩
  · simp [mixed,ht]
  obtain ⟨hl,hr⟩ := mem_meet.mp hw
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hl
  obtain ⟨v,hv,hv'⟩ := mem_image.mp hr
  have H : meet (pad X) (pad X) t ⊆ pad (meet X X (u+v)) := by
    intro w hw
    obtain ⟨hl,hr⟩ := mem_meet.mp hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hl
    obtain ⟨y,hy,hy'⟩ := mem_image.mp hr
    have he := east_carry h hu hv hx hy (by rw [hv',hy',add_sub_cancel,add_sub_cancel])
    exact mem_image.mpr ⟨x,mem_meet.mpr ⟨hx,by simpa only [he,add_sub_cancel_left]⟩,rfl⟩
  exact (card_le_card H).trans (card_image_le.trans (hc _))

variable (c : Cyclic m R) (h : 2 ∣ R)

def shop (f : Bool × Bool × Bool) :=
  (c.cut h f.1 f.2.1).filter (fun x => east x.1 = f.2.2)

lemma shop_bound (f : Bool × Bool × Bool) : Bound (pad (shop c h f)) (pad (shop c h f)) 2 := by
  apply east_bound (a := f.2.2) (fun _ hx => (mem_filter.mp hx).2)
  intro t
  apply le_trans _ (c.cut_bound h f.1 f.2.1 f.1 f.2.1 t)
  apply card_le_card
  intro x hx
  obtain ⟨hx,hy⟩ := mem_meet.mp hx
  exact mem_meet.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1⟩

lemma shop_inside (f : Bool × Bool × Bool) : pad (shop c h f) ⊆ plate (c.crown h) := by
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  apply Trident.spread_mem.mpr
  refine ⟨0,mem_insert_self ..,?_⟩
  rw [sub_zero]
  refine mem_image.mpr ⟨x,Trident.spread_mem.mpr ⟨0,?_,?_⟩,rfl⟩
  · exact mem_product.mpr ⟨mem_insert_self ..,mem_insert_self ..⟩
  · rw [sub_zero]
    exact c.into_rim h (mem_filter.mp hx).1

lemma shop_big (h4 : 4 ∣ R) :
    ∃ f, R ≤ 64 * (pad (shop c h f)).card := by
  let I := univ (α := Bool × Bool × Bool)
  obtain ⟨f,_,hd⟩ := I.exists_max_image (fun f => (shop c h f).card) univ_nonempty
  have hx : c.rim h ⊆ I.biUnion (shop c h) := by
    intro x hx
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨(a.1,a.2,east x.1),mem_univ _,mem_filter.mpr ⟨ha,rfl⟩⟩
  have hc : R ≤ (c.crown h).card := by
    have hsub : univ ⊆ c.crown h + c.crown h := fun x _ =>
      Finset.mem_add.mpr (c.crown_cover h h4 x)
    have hcard := (card_le_card hsub).trans card_add_le
    rw [card_univ,Fintype.card_prod,ZMod.card] at hcard
    nlinarith
  have he : c.crown h ⊆ fee R + c.rim h := by
    intro x hx
    obtain ⟨y,hy,hy'⟩ := Trident.spread_mem.mp hx
    exact Finset.mem_add.mpr ⟨y,hy,x-y,hy',add_sub_cancel ..⟩
  have hh := (card_le_card hx).trans (card_biUnion_le_card_mul I _ _ hd)
  have HI : I.card = 8 := by simp [I]
  refine ⟨f,?_⟩
  rw [pad,card_image_of_injective _ flat_inj]
  rw [HI] at hh
  exact (hc.trans ((card_le_card he).trans card_add_le)).trans
    ((Nat.mul_le_mul (fee_card R) hh).trans_eq (by ring))

theorem mark (h4 : 4 ∣ R) (hr : 128 ≤ R) :
    ∃ f : Bool → Finset (ZMod (R*R)),
      Beacon.Mark (fun _ : Unit => plate (c.crown h)) (fun b _ => f b)
        (R*R) 16384 65536 := by
  obtain ⟨a,ha⟩ := shop_big c h h4
  obtain ⟨U,V,hu,hv,hl,hr',hop⟩ := two_ports (shop_bound c h a)
  have sub := shop_inside c h a
  refine ⟨fun b => if b then V else U,fun _ _ => plate_cover (c.crown_cover h h4),
    fun _ _ => plate_bound (c.crown_bound h),?_,?_,fun _ _ => hop⟩
  · intro b _;cases b
    · exact hu.trans sub
    · exact hv.trans sub
  · intro b _
    have H : R ≤ 256 * (if b then V else U).card := by
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte] <;> omega
    exact (Nat.mul_le_mul H H).trans_eq (by ring)

end Erdos749.Lagoon
