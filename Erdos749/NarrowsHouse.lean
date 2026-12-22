import Erdos749.NarrowsFunds

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Roof roof attic lifts Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

open Packets

def house (A : Set ℕ) (P : Plate n) := Grove.slab (store P) (attic A n)

variable {A : Set ℕ} {P : Plate n}

lemma extent (hx : x ∈ house A P) : 4^n ≤ x ∧ x < 4^(n+run n+1) :=
  by rw [Nat.add_assoc]; exact Grove.extent (fun _ => Shoal.attic_bound) hx

lemma house_mem (hx : x ∈ house A P) :
    (x:Word n) ∈ store P ∧ x/4^n ∈ lifts A n := by
  obtain ⟨p,hp,u,hu,rfl⟩ := Fjord.mem_join.mp hx
  rw [Fjord.low_attach,Fjord.attach,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt p.val_lt,zero_add,add_zero]
  exact ⟨hp,hu⟩

lemma house_empty (A : Set ℕ) (n : ℕ) : house A (nap n) = ∅ := by
  simp [house,Grove.slab,Fjord.join]

lemma house_fill (h : Roof K A) (hs : Fjord.Deck C (store P))
    (hl : 3*4^n ≤ t) (hu : t < 3*4^(n+run n)) :
    ∃ x ∈ house A P, ∃ y ∈ house A P, x+y=t := by
  have ht : t ∈ Grove.strip n (3*4^run n) := by
    refine mem_Ico.mpr ⟨hl,hu.trans_le ?_⟩
    rw [pow_add]
    rw [add_mul]
    exact le_trans (le_of_eq (by ring)) (Nat.le_add_right ..)
  obtain ⟨hm,he⟩ := Grove.digit ht
  obtain ⟨x,hx,y,hy,hsum⟩ := Set.mem_add.mp (h.cover (t/4^n-3))
  obtain ⟨u,hu,v,hv,hz⟩ := Grove.fill hs
    (Shoal.attic_mem.mpr ⟨by omega,hx⟩ : x ∈ attic A n)
    (Shoal.attic_mem.mpr ⟨by omega,hy⟩) (Nat.mod_lt t (by positivity))
  exact ⟨u,hu,v,hv,hz.trans (by rw [hsum,he])⟩

lemma house_same (h : Roof K A) (hs : Fjord.Deck C (store P)) (t : ℕ) :
    Packets.ways (house A P) (house A P) t ≤ C*(4*(16*K*run n)) :=
  Grove.same hs (h.cap_attic n) t

end Erdos749.Narrows
