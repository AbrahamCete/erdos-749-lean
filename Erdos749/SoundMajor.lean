import Erdos749.SoundMinor

/-! The common offset is rounded only in the short-gap graph.
One array entry per pair, of width four times the cutoff, suffices. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos749.Sound
open Erdos749.Reed
open scoped BigOperators
open Draw Real
variable {I : Type} {a b d h k m n r u v w : ℕ} {i j : I}
variable {L M : Finset I} {V : Finset ℕ} {x y : Letter I} {t : ℕ} {Z O : Chart I}
variable {e : ℕ}

def late (e u : ℕ) := (range (u+1)).filter fun v => v ∉ early u (arm e u)

def mesh (e u : ℕ) := 2^(u - 4*gap e)
def snap (e u a : ℕ) := a / mesh e u * mesh e u
def sketch (e u : ℕ) (O : Chart I) : Chart I := fun i j => snap e u (O i j)

def quota (e : ℕ) := 2^(509*e+16)
def Joint (L : Finset I) (h e : ℕ) (C : Finset (Chart I)) (S : WordSet I) :=
  ∀ u ≤ h, ∀ Z ∈ C, ∀ r < 2^(u+8), ∀ t < 2^(u+8),
    ∀ O : Chart I, (∀ i j, O i j < 2^u) →
      Budget S L u r t Z (sketch e u O) (late e u) (roundPrice e)

@[simp] lemma mem_late : v ∈ late e u ↔ v ≤ u ∧ v ∉ early u (arm e u) := by
  simp [late]

lemma late_close (hv : v ∈ late e u) : 32*gap e ≤ u ∧ u ≤ v+4*gap e := by
  simp only [mem_late,early,mem_range,edge,arm] at hv
  split_ifs at hv <;> omega

lemma mesh_pos (e u : ℕ) : 0 < mesh e u := Nat.two_pow_pos _

lemma snap_le (a e u : ℕ) : snap e u a ≤ a := Nat.div_mul_le_self ..

lemma snap_close (hv : v ∈ late e u) (a : ℕ) : a < snap e u a + 2^v := by
  have hh : mesh e u ≤ 2^v := Nat.pow_le_pow_right (by decide)
    (Nat.sub_le_iff_le_add.mpr (late_close hv).2)
  have he := Nat.mod_add_div a (mesh e u)
  have hm := Nat.mod_lt a (mesh_pos e u)
  rw [snap,mul_comm]
  omega

lemma snap_digits (ha : a < 2^u) : a / mesh e u < 2^(4*gap e) := by
  rw [Nat.div_lt_iff_lt_mul (mesh_pos ..),mesh,← pow_add]
  exact ha.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

abbrev Template (I : Type) (e : ℕ) := I → I → Fin (2^(4*gap e))

def drawChart (u : ℕ) (T : Template I e) : Chart I := fun i j => (T i j).val * mesh e u

lemma template_bound [Fintype I] (he : 64 ≤ e) (hi : Fintype.card I ≤ 2^(122*e)) :
    Fintype.card (Template I e) ≤ 2^(quota e) := by
  simp only [Template,Fintype.card_fun,Fintype.card_fin,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact Power.mul (Power.mul (Power.mul (show 4 ≤ 2^2 by decide)
    (le_rfl : gap e ≤ 2^(244*e)) le_rfl) hi le_rfl) hi (by omega)

lemma quota_money (he : 64 ≤ e) (hu : u ≤ 2^(507*e)) :
    quota e + quota e + (u+8) + (u+8) + margin e ≤ broad e := by
  have hh : margin e ≤ quota e := Power.relax (margin_le he) (by omega)
  have hx : u+8 ≤ quota e := Power.add hu
    (Power.relax (show 8 ≤ 2^3 by decide) (by omega)) (by omega)
  have hb : broad e = quota e * 2^8 := by rw [broad,quota,← pow_add]
  omega

lemma credit_levels (e : ℕ) : 507*e+1+8 ≤ margin e := by have := plenty e; omega

variable {C : Finset (Chart I)}

abbrev Details (I : Type) (e u : ℕ) := Chart I × Template I e × Fin (2^(u+8)) × Fin (2^(u+8))
def menus [Fintype I] (C : Finset (Chart I)) (e u : ℕ) : Finset (Details I e u) :=
  C ×ˢ univ ×ˢ univ ×ˢ univ

lemma menus_card [Fintype I] (he : 64 ≤ e) (hi : Fintype.card I ≤ 2^(122*e))
    (hc : #C ≤ 2^(quota e)) (u : ℕ) :
    #(menus C e u) ≤ 2^(quota e + quota e + (u+8) + (u+8)) := by
  simp only [menus,card_product,card_univ,Fintype.card_fin]
  have hw := template_bound he hi
  exact Power.mul hc (Power.mul hw (Power.mul (le_rfl : 2^(u+8) ≤ 2^(u+8))
    (le_rfl : 2^(u+8) ≤ 2^(u+8)) le_rfl) le_rfl) (by omega)

theorem Canvas.large [Fintype I] (c : Canvas L e h)
    (hi : Fintype.card I ≤ 2^(122*e)) (hc : #C ≤ 2^(quota e)) :
    Safe (toss L (amp e) h) (Joint L h e C) (exp (-8)) := by
  let R (u : ℕ) (S : WordSet I) := ∀ d ∈ menus C e u,
    Budget S L u d.2.2.1 d.2.2.2 d.1 (drawChart u d.2.1) (late e u) (roundPrice e)
  have hp : ∀ u ∈ range (h+1), Safe (toss L (amp e) h) (R u) (exp (-(margin e:ℝ))) := by
    intro u hu
    have hu' := Nat.lt_succ_iff.mp (mem_range.mp hu)
    apply Safe.group (menus_card c.start hi hc u) (quota_money c.start (hu'.trans c.high))
    intro d _
    by_cases hz : 32*gap e ≤ u
    · apply (plot_near hu' (Subset.refl L) (gap_pos e) hz
        (V:=late e u) (fun _ hv => (late_close hv).2)
        (fun _ hv => (mem_late.mp hv).1) c.saved (broad e) d.2.2.1 d.2.2.2 d.1
        (drawChart u d.2.1)).weaken
      exact fun _ _ hs => le_trans hs (joint_bill c.start c.count)
    · apply select_tiny
      intro S _
      have hx : plot L u d.2.2.1 d.2.2.2 d.1 (drawChart u d.2.1) (late e u) = ∅ := by
        apply eq_empty_of_forall_notMem
        rintro ⟨x,y⟩ hxy
        exact hz (late_close (plot_ends hxy).2.2.2.1).1
      simp [Budget,hx,occupied]
  have hs := Safe.group (R:=R) c.levels (credit_levels e) hp
  norm_num only [Nat.cast_ofNat] at hs
  apply hs.weaken
  intro S _ hs u hu Z hz r hr t ht O ho
  let T : Template I e := fun i j => ⟨_,snap_digits (e:=e) (ho i j)⟩
  exact hs u (mem_range.mpr (by omega)) (Z,T,⟨r,hr⟩,⟨t,ht⟩) (by simp [menus,hz])

end Erdos749.Sound
