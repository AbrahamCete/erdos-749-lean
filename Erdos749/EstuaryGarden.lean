import Erdos749.EstuaryVolume

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Estuary
open Trellis Harbor Splice Narrows
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {P : Plate n} {F : Fleet} {A : Set ℕ} {b₀ B : ℝ} {w w' : ℕ → ℕ}
open Shoal (attic Roof)

def plot (k : ℕ) (A : Set ℕ) (P : Plate n) := Grove.slab (slice k P) (attic A n)

def garden (w : ℕ → ℕ) (A : Set ℕ) (F : Fleet) : Set ℕ :=
  {x | ∃ n, x ∈ plot (w n) A (F n)}

lemma slab_mono {P Q : Finset (Word n)} {S : Finset ℕ}
    (h : P ⊆ Q) : Grove.slab P S ⊆ Grove.slab Q S := by
  intro z hz
  obtain ⟨p,hp,u,hu,rfl⟩ := Fjord.mem_join.mp hz
  exact Fjord.mem_join.mpr ⟨p,h hp,u,hu,rfl⟩

lemma plot_house (k : ℕ) (A : Set ℕ) (P : Plate n) : plot k A P ⊆ house A P :=
  slab_mono (slice_store ..)

lemma garden_village (w : ℕ → ℕ) (A : Set ℕ) (F : Fleet) :
    garden w A F ⊆ village A F := by
  rintro _ ⟨n,hx⟩
  exact ⟨n,plot_house _ _ _ hx⟩

lemma garden_mono (h : w ≤ w') (A : Set ℕ) (F : Fleet) :
    garden w A F ⊆ garden w' A F := by
  rintro _ ⟨n,hx⟩
  exact ⟨n,slab_mono (slice_mono (h n) _) hx⟩

/-- A single cyclic success propagates to every period throughout
the cluster. Account for the carry with the second high translate. -/
lemma plot_hit (ha : Roof K A)
    (hs : ∃ p ∈ slice k P, ∃ q ∈ slice k P, p+q=(t:Word n))
    (hl : 3*4^n ≤ t) (hu : t < 3*4^(n+run n)) :
    ∃ x ∈ plot k A P, ∃ y ∈ plot k A P, x+y=t := by
  have ht : t ∈ Grove.strip n (3*4^run n) := by
    refine mem_Ico.mpr ⟨hl,hu.trans_le ?_⟩
    rw [pow_add,add_mul]
    exact le_trans (le_of_eq (by ring)) (Nat.le_add_right ..)
  obtain ⟨hm,he⟩ := Grove.digit ht
  obtain ⟨x,hx,y,hy,hsum⟩ := Set.mem_add.mp (ha.cover (t/4^n-3))
  obtain ⟨p,hp,q,hq,hpq⟩ := hs
  have hr : (p.val+q.val)%4^n=t%4^n :=
    (ZMod.natCast_eq_natCast_iff (p.val+q.val) t (4^n)).mp
      (by rw [Nat.cast_add,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]; exact hpq)
  let c := (p.val+q.val)/4^n
  have hc : c < 2 := by
    rw [show c = _ from rfl, Nat.div_lt_iff_lt_mul (by positivity)]
    have := ZMod.val_lt p; have := ZMod.val_lt q
    omega
  have h₁ : t%4^n+4^n*c=p.val+q.val := by rw [← hr]; exact Nat.mod_add_div ..
  have hx' : x ∈ attic A n := Shoal.attic_mem.mpr ⟨by omega,hx⟩
  have hy' : y ∈ attic A n := Shoal.attic_mem.mpr ⟨by omega,hy⟩
  refine ⟨_,Grove.place hp hx' (i:=1) (Or.inl rfl),
    _,Grove.place hq hy' (i:=2-c) (by interval_cases c <;> decide),?_⟩
  rw [Fjord.attach_add,← h₁,add_assoc,← mul_add,show c+(x+1+(y+(2-c)))=x+y+3 by omega,hsum,he]

lemma reap (ha : Roof K A) (hn : Mature n) (hf : Result A F C L b₀ (F n))
    (hw : k ≤ w n) (hl : 3*4^n ≤ t) (hu : t < 3*4^(n+run n))
    (hz : (t:Word n) ∉ blanks hn (Narrows.chart n) k) :
    t ∈ garden w A F + garden w A F := by
  obtain ⟨x,hx,y,hy,he⟩ := plot_hit ha (slice_hit hn hf hz) hl hu
  have hh : plot k A (F n) ⊆ plot (w n) A (F n) := slab_mono (slice_mono hw _)
  exact Set.mem_add.mpr ⟨x,⟨n,hh hx⟩,y,⟨n,hh hy⟩,he⟩

end Erdos749.Estuary
