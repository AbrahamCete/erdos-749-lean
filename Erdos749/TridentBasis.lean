import Erdos749.TridentLine

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trident
open Trellis Harbor

open scoped BigOperators
open Function
open Page (Covers)
open Erdos749.Packets.Lift (Slopes slopes_exist two_roots)
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


lemma rows {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {D E : Finset A} {S T : Finset B} (hd : Covers D E) (hs : Covers S T) (w w' : A → B) :
    Covers (attachRows D S w) (attachRows E T w') := by
  rintro ⟨x,y⟩
  obtain ⟨a,ha,b,hb,hx⟩ := hd x
  obtain ⟨c,hc,d,hd,hy⟩ := hs (y-(w a+w' b))
  exact ⟨(a,c+w a),in_rows.mpr ⟨ha,by simpa⟩,(b,d+w' b),in_rows.mpr ⟨hb,by simpa⟩,
    Prod.ext hx (by change c+w a+(d+w' b) = y;rw [add_add_add_comm,hy,sub_add_cancel])⟩

lemma transported {K V W : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] {D E : Finset W} (G : V ≃ₗ[K] W) (h : Covers D E) :
    Covers (returnSet G D) (returnSet G E) := by
  intro z
  obtain ⟨x,hx,y,hy,he⟩ := h (G z)
  exact ⟨G.symm x,by simpa,G.symm y,by simpa,by rw [← map_add,he,G.symm_apply_apply]⟩

variable [Fact p.Prime]

def cones (S : Slopes p) (d : ℕ) : Finset (Box p d) :=
  Fintype.piFinset (fun _ : Fin d => fan S)

lemma box_card (p d : ℕ) [Fact p.Prime] :
    Fintype.card (Box p d) = p^(d+d) := by
  unfold Box Pt
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_prod,ZMod.card,mul_pow,pow_add]

lemma cones_card (S : Slopes p) (d : ℕ) : (cones S d).card ≤ 3^d * p^d := by
  rw [cones,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,← mul_pow]
  exact Nat.pow_le_pow_left (fan_size S) d

lemma cones_cap (S : Slopes p) (d : ℕ) : Bound (cones S d) (cones S d) (18^d) := by
  intro z
  let L := Fintype.piFinset fun i : Fin d => Trellis.meet (fan S) (fan S) (z i)
  have he : Trellis.meet (cones S d) (cones S d) z ⊆ L := by
    intro x hx
    obtain ⟨hx,hy⟩ := mem_meet.mp hx
    exact Fintype.mem_piFinset.mpr fun i => mem_meet.mpr
      ⟨Fintype.mem_piFinset.mp hx i,Fintype.mem_piFinset.mp hy i⟩
  apply (card_le_card he).trans
  rw [show L = _ from rfl,Fintype.card_piFinset]
  have hh : ∏ _i : Fin d, (18:ℕ) = 18^d := by simp
  rw [← hh]
  exact Finset.prod_le_prod fun i _ => fan_bound S (z i)

lemma cones_full (S : Slopes p) (d : ℕ) : Covers (cones S d) (cones S d) := by
  intro z
  choose x hx y hy he using fun i => fan_full S (z i)
  exact ⟨x,Fintype.mem_piFinset.mpr hx,y,Fintype.mem_piFinset.mpr hy,funext he⟩

lemma cones_line (S : Slopes p) (x y : Box p d) (hy : y ≠ 0) :
    (ray (K:=ZMod p) (cones S d) x y).card ≤ 6 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hy
  refine le_trans (card_le_card ?_) (line_fan S hi (x i))
  intro t ht
  exact mem_filter.mpr ⟨mem_univ _,Fintype.mem_piFinset.mp (mem_filter.mp ht).2 i⟩

end Erdos749.Trident
