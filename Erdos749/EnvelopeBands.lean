import Erdos749.EnvelopeVolume

open Finset Filter AdditiveCombinatorics Erdos749.Packets Erdos749.Projection
open scoped Classical Pointwise
noncomputable section
namespace Erdos749.Trap.Envelope

variable {A B D : Set ℕ} {E F G T U : Finset ℕ}
  {R : ℕ → Prop} {a b c d k n m r s u v w i j M N H : ℕ}

variable {g p l t z y x L K : ℕ} {I : Finset ℕ} {P : Finset Pair} {f φ : ℕ → ℕ}

/-! A residue class of a window has a prescribed minimum spacing.
At sufficiently large spacings all small forbidden patterns in that
class fit the catalogue. -/

lemma sparsify (hf : Monotone f) (ht : k+2 ≤ f M) (he : a*(k+2) ≤ f M)
    (hm : 0 < M) (hw : F ⊆ range (M^a))
    (hs : ∀ x ∈ F, ∀ y ∈ F, x < y → M ≤ y-x)
    (hu : ∀ x ∈ F, u+x ∈ B) (hc : compatible (host f) B (k+1)) :
    avoids reserved (k+1) F := by
  intro T hl hp
  by_contra! hh
  obtain ⟨G,hg,hG⟩ := exists_subset_card_eq (show k+2 ≤ T.card from hh)
  have hy : G ⊆ F := hg.trans hl
  have ha : allowed f G := by
    refine ⟨hp.subset hg,?_⟩
    intro x hx y hy' hh
    have h := hs _ (hy hx) _ (hy hy') hh
    refine ⟨(hy.trans hw).trans (range_mono ?_),hG.le.trans (ht.trans (hf h))⟩
    rw [hG]
    have hb := (Nat.le_div_iff_mul_le (by omega : 0 < k+2)).mpr (he.trans (hf h))
    exact (Nat.pow_le_pow_right hm hb).trans (Nat.pow_le_pow_left h _)
  obtain ⟨n,hn⟩ := stores f ha
  have := (mixed_at (fun _ hx => hu _ (hy hx)) hn).trans (hc _)
  omega

lemma finite (hf : Monotone f) (ht : k+2 ≤ f (2^s)) (he : a*(k+2) ≤ f (2^s))
    (hw : F ⊆ range (2^(s*a)))
    (hu : ∀ x ∈ F, u+x ∈ B) (hc : compatible (host f) B (k+1)) :
    F.card ≤ 2^s*(1+5*(s*a))^k := by
  let M := 2^s
  have hm : 0 < M := by unfold M; positivity
  have h (i : ℕ) : (F.filter (fun x => x%M = i)).card ≤ (1+5*(s*a))^k := by
    let V := F.filter (fun x => x%M = i)
    have hv : V ⊆ F := filter_subset _ _
    have hl : V ⊆ range (M^a) := by simpa [M,pow_mul] using hv.trans hw
    have hs (x) (hx : x ∈ V) (y) (hy : y ∈ V) (hxy : x < y) : M ≤ y-x := by
      have hh : y ≡ x [MOD M] := (mem_filter.mp hy).2.trans (mem_filter.mp hx).2.symm
      by_contra! hh'
      exact hxy.not_ge (hh.le_of_lt_add (by omega))
    have ha := sparsify hf ht he hm hl hs (fun _ hx => hu _ (hv hx)) hc
    have hb := local_bound special_budget (by decide : 0 < 1) (open_bands (s*a)) ha
      (a := 0) (by simpa using hv.trans hw)
    rw [one_mul] at hb
    exact hb.trans (Nat.pow_le_pow_left (allowance_bound _) _)
  have hm' : Set.MapsTo (fun x => x%M) F (range M) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hm)
  rw [card_eq_sum_card_fiberwise hm']
  exact (sum_le_sum (s := range M) (fun i _ => h i)).trans_eq
    (by rw [sum_const,smul_eq_mul,card_range])

theorem windows (hf : Monotone f) (ht : k+2 ≤ f (2^s)) (he : a*(k+2) ≤ f (2^s))
    (hc : compatible (host f) B (k+1)) (u : ℕ) :
    (window B u (2^(s*a))).card ≤ 2^s*(1+5*(s*a))^k := by
  let V := (window B u (2^(s*a))).image (fun x => x-u)
  have hh : V.card = (window B u (2^(s*a))).card := by
    refine card_image_of_injOn ?_
    intro x hx y hy h
    have := (mem_window.mp hx).1
    have := (mem_window.mp hy).1
    dsimp at h
    omega
  rw [← hh]
  refine finite hf ht he ?_ (u := u) ?_ hc
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    have := mem_window.mp hy
    exact mem_range.mpr (by omega)
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [Nat.add_sub_of_le (mem_window.mp hy).1]
    exact (mem_window.mp hy).2.2

end Erdos749.Trap.Envelope
