import Erdos749.CoralRoots

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Coral

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B C D L R M N : ℕ}

lemma fan {α β : Type} [AddCommGroup α] [DecidableEq α] (X : Finset α) (Y : β → Finset α)
    (I : Finset β) (h : ∀ i, Bound X (Y i) B) :
    Bound X (I.biUnion Y) (I.card * B) := by
  intro t
  refine (Harbor.by_cover (meet X (I.biUnion Y) t) I (fun i => meet X (Y i) t) ?_).trans ?_
  · intro x hx
    obtain ⟨hl,hr⟩ := mem_meet.mp hx
    obtain ⟨i,hi,h'⟩ := mem_biUnion.mp hr
    exact ⟨i,hi,mem_meet.mpr ⟨hl,h'⟩⟩
  · exact (sum_le_card_nsmul I _ B (fun i _ => h i t)).trans (by rw [smul_eq_mul])

namespace Cyclic
variable [NeZero R] (c : Cyclic m R) (h : 2 ∣ R)

theorem cut_bound (a b i j : Bool) : Bound (c.cut h a b) (c.cut h i j) 2 := by
  intro z
  let X := meet (c.cut h a b) (c.cut h i j) z
  change X.card ≤ 2
  rcases X.eq_empty_or_nonempty with hX|⟨w,hw⟩
  · simp [hX]
  let u := c.w (flip a z.1)
  let v := c.w (flip b z.2)
  have he (_ : a ≠ i) (hj : b ≠ j) (hu : u = 1) (hv : v = 1) : False := by
    have hz : z = 0 := Prod.ext (flip_inj a ((c.eq_one.mp hu).trans (by simp [flip])))
      (flip_inj b ((c.eq_one.mp hv).trans (by simp [flip])))
    obtain ⟨hw,hw'⟩ := mem_meet.mp hw
    exact clash ((c.mem_cut h).mp hw).2 ((c.mem_cut h).mp hw').2 hj (by rw [add_sub_cancel,hz])
  obtain ⟨r,s,hs⟩ := roots (a=i) (b=j) (c.nz _) (c.nz _) he
  refine two X (fun x => c.w (flip a x.1)) ((c.cut_inj h a b).mono
    (fun _ hx => (mem_meet.mp hx).1)) r s ?_
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_meet.mp hx
  have hh := ((c.mem_cut h).mp hx).1
  have H := ((c.mem_cut h).mp hx').1
  rw [Prod.fst_sub,Prod.snd_sub,c.signs a i,c.signs b j] at H
  apply hs
  unfold test
  rw [← hh,add_sub_cancel_left]
  exact ⟨c.nz _,c.nz _,H.trans hh.symm⟩

def rim := univ.biUnion (fun ab : Bool × Bool => c.cut h ab.1 ab.2)

lemma into_rim {a b : Bool} {x : Room R} (hx : x ∈ c.cut h a b) : x ∈ c.rim h :=
  mem_biUnion.mpr ⟨(a,b),mem_univ _,hx⟩

lemma spread_rim {X : Finset (Room R)} (hx : ∀ a b, Bound X (c.cut h a b) B) :
    Bound X (c.rim h) (4*B) := by
  have H := fan X (fun ab : Bool × Bool => c.cut h ab.1 ab.2) univ
    (fun ab => hx ab.1 ab.2)
  simpa only [card_univ,Fintype.card_prod,Fintype.card_bool,rim] using H

theorem rim_bound : Bound (c.rim h) (c.rim h) 32 := by
  refine c.spread_rim h (B := 8) ?_
  intro a b z
  rw [Harbor.mixed_symm]
  exact c.spread_rim h (B := 2) (c.cut_bound h a b) z

end Cyclic

end Erdos749.Coral
