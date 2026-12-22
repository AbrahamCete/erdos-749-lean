import Erdos749.FjordTree

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology BigOperators
noncomputable section
namespace Erdos749.Fjord
open Trellis Harbor Packets
open Page (Covers)

variable {a b c d e h i j k l m n p q r s t u v w x y z C D K L M N R T W : ℕ}

/-! Increasing epochs. The choice of branching and depth can be delayed
until the *infinite* calendar is built; neither need be fixed. -/

variable {F G : Calendar} {H J : ℕ} {D B : ℕ → ℕ}

structure Schedule (D B : ℕ → ℕ) : Prop where
  depth : Monotone D
  spread : Monotone B
  span : ∀ m, m ≤ B m * D m

def Book (C J : ℕ) (D B : ℕ → ℕ) (F : Calendar) : Prop :=
  ∀ m, Panel C J (D m+1) (B m) m (2^m) F

lemma Panel.increase (h : Panel C J d b m N F) (hr : Resources C J) (hd : d ≤ e)
    (hb : b ≤ k) (hm : m ≤ n) : Panel C J e k n N F :=
  ⟨(h.raise hr hd hm).ready,(h.raise hr hd hm).peak,
   h.sum.trans (Nat.mul_le_mul_right _ (allowance_mono hr.pos hd hb hm))⟩

lemma Panel.copy (h : Panel C J d b m N F) (he : ∀ i < N, G i = F i) :
    Panel C J d b m N G := by
  refine ⟨fun i hi => ?_,fun i hi => ?_,?_⟩
  · rw [he i hi]; exact h.ready _ hi
  · rw [load_copy (fun j hj => he _ (hj.trans_lt hi))]
    exact h.peak _ hi
  · rw [totalLoad_copy he]
    exact h.sum

lemma epoch (hr : Resources C J) (hs : Schedule D B)
    (hf : Panel C J (D m+1) (B m) m (2^m) F) :
    ∃ U, Panel C J (D (m+1)+1) (B (m+1)) (m+1) (2^(m+1)) U ∧
      ∀ i < 2^m, U i = F i := by
  obtain ⟨G,hg⟩ := tree hr (hs.span m)
  have hb (u : ℕ) (hu : u < 2^m) : band (2^m+u) = band 1+m := by
    simpa only [one_mul] using band_block (by decide : 1 ≠ 0) hu
  obtain ⟨U,he,hu,hsum⟩ := row hr le_rfl (Nat.le_add_left ..) le_rfl le_rfl hb hf.ready hg
  refine ⟨U,Panel.increase (d:=D m+1) (b:=B m) (m:=m) ?_ hr
    (Nat.succ_le_succ (hs.depth (Nat.le_succ _))) (hs.spread (Nat.le_succ _)) (Nat.le_succ _),he⟩
  rw [pow_succ,mul_two]
  refine ⟨fun i hi => ?_,fun i hi => ?_,?_⟩
  · by_cases h : i < 2^m
    · exact (hf.copy he).ready _ h
    · have h' := (hu (i-2^m) (by omega)).1
      rwa [Nat.add_sub_of_le (by omega : 2^m ≤ i)] at h'
  · by_cases h : i < 2^m
    · exact (hf.copy he).peak _ h
    · have h' := (hu (i-2^m) (by omega)).2
      rwa [Nat.add_sub_of_le (by omega : 2^m ≤ i)] at h'
  · rw [totalLoad_step,mul_add]
    exact Nat.add_le_add (hf.copy he).sum hsum

lemma consistent {P : ℕ → Calendar → Prop} (h₀ : ∃ F, P 0 F)
    (hs : ∀ m F, P m F → ∃ U, P (m+1) U ∧ ∀ i < 2^m, U i = F i)
    (hc : ∀ m F G, P m F → (∀ i < 2^m, G i = F i) → P m G) : ∃ F, ∀ m, P m F := by
  let A (m : ℕ) := {F // P m F}
  have hh (m : ℕ) (f : A m) : ∃ g : A (m+1), ∀ i < 2^m, g.val i = f.val i := by
    obtain ⟨U,hU,he⟩ := hs m f.val f.property
    exact ⟨⟨U,hU⟩,he⟩
  choose next hn using hh
  let u : (m : ℕ) → A m := Nat.rec ⟨h₀.choose,h₀.choose_spec⟩ next
  have he (m n : ℕ) (i : ℕ) (hm : m ≤ n) (hi : i < 2^m) : (u n).val i = (u m).val i := by
    induction n,hm using Nat.le_induction with
    | base => rfl
    | succ n h ih =>
      have h' := hn n (u n) i (hi.trans_le (Nat.pow_le_pow_right (by decide) h))
      exact h'.trans ih
  refine ⟨fun i => (u i).val i,fun m => hc _ _ _ (u m).property ?_⟩
  intro i hi
  rcases le_total m i with h|h
  · exact he _ _ _ h hi
  exact (he _ _ _ h Nat.lt_two_pow_self).symm

theorem calendar (hr : Resources C J) (hs : Schedule D B) : ∃ F, Book C J D B F := by
  apply consistent (P:=fun m F => Panel C J (D m+1) (B m) m (2^m) F)
  · exact ⟨_,(atom_panel hr _).raise hr (Nat.zero_le _) le_rfl⟩
  · exact fun _ _ hf => epoch hr hs hf
  · exact fun _ _ _ hf he => hf.copy he

lemma Book.tile (h : Book C J D B F) (n : ℕ) : Tile (C^(D n+1)) n (F n) :=
  (h n).ready n Nat.lt_two_pow_self

lemma Book.mean (h : Book C J D B F) (n : ℕ) (hn : 1 ≤ n) :
    totalLoad F n ≤ allowance J (D (band n+1)+1) (B (band n+1)) (band n+1) * (2*n) := by
  have hh : 2^(band n+1) ≤ 2*n := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (band_lower (by omega))
  exact (totalLoad_mono F (band_upper n).le).trans
    ((h _).sum.trans (Nat.mul_le_mul_left _ hh))

end Erdos749.Fjord
