import Erdos749.OrchardWords

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

open scoped Pointwise
open Submodule Module
variable {K ι X : Type} [Field K] [Fintype ι]

variable {Y : Type} [Fintype Y]

/-- Pull a space back from observations on a fibre. -/
def along (u : Y → X) (V : Submodule K (X → K)) : Submodule K (X → K) :=
  let ρ := LinearMap.funLeft K K u
  (V.map ρ).comap ρ

omit [Fintype Y] in
lemma along_iff {u : Y → X} {V : Submodule K (X → K)} {f : X → K} :
    f ∈ along u V ↔ ∃ g ∈ V, ∀ y, g (u y) = f (u y) := by
  simp only [along, Submodule.mem_comap, Submodule.mem_map, funext_iff]
  rfl

omit [Fintype Y] in
lemma le_along (u : Y → X) (V : Submodule K (X → K)) : V ≤ along u V :=
  fun f hf => along_iff.mpr ⟨f, hf, fun _ => rfl⟩

omit [Fintype Y] in
lemma along_congr {u : Y → X} {V : Submodule K (X → K)} {f g : X → K}
    (h : ∀ y, f (u y) = g (u y)) (hf : f ∈ along u V) : g ∈ along u V := by
  obtain ⟨t, ht, he⟩ := along_iff.mp hf
  exact along_iff.mpr ⟨t, ht, fun y => (he y).trans (h y)⟩

variable (z : ι → X → K) (u : Y → X)

omit [Fintype Y] in
theorem thin_stable (hd : ∀ k ≤ Fintype.card ι + 1, linear z ^ k ≤ along u (thin z))
    (i : ι) {f} (hf : f ∈ along u (thin z)) : z i * f ∈ along u (thin z) := by
  obtain ⟨g, hg, he⟩ := along_iff.mp hf
  refine along_congr (f := z i * g) (fun y => by simp [he]) ?_
  have h : linear z * thin z ≤ along u (thin z) := by
    rw [linear, thin, span_mul_span, span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨s, rfl⟩, rfl⟩
    change z j * (∏ i ∈ s, z i) ∈ along u (thin z)
    apply hd (s.card + 1) (Nat.succ_le_succ (card_le_univ s))
    rw [pow_succ']
    exact mul_mem_mul (var_mem z _) (product_linear z _)
  exact h (mul_mem_mul (var_mem z i) hg)

/-- Products of affine separators interpolate an arbitrary finite sample. -/
theorem interpolate (sep : ∀ y y' : Y, (∀ i, z i (u y) = z i (u y')) → y = y')
    (hd : ∀ k ≤ Fintype.card ι + 1, linear z ^ k ≤ along u (thin z)) :
    Fintype.card Y ≤ 2 ^ Fintype.card ι := by
  let V := along u (thin z)
  have ho : (1 : X → K) ∈ V := le_along u _ (by simpa using thin_mem z ∅)
  have hat (x : Y) (s : Finset Y) (hx : x ∉ s) :
      ∃ f ∈ V, f (u x) = 1 ∧ ∀ y ∈ s, f (u y) = 0 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, ho, rfl, by simp⟩
    | @insert y s hy ih =>
      simp only [mem_insert, not_or] at hx
      obtain ⟨hxy, hx⟩ := hx
      obtain ⟨f, hf, he, hz⟩ := ih hx
      obtain ⟨i, hi⟩ := not_forall.mp (mt (sep x y) hxy)
      refine ⟨(z i (u x) - z i (u y))⁻¹ • (z i * f - z i (u y) • f),
        V.smul_mem _ (V.sub_mem (thin_stable z u hd i hf) (V.smul_mem _ hf)), ?_, ?_⟩
      · simp [he, inv_mul_cancel₀ (sub_ne_zero.mpr hi)]
      · intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · simp
        · simp [hz t ht]
  let ρ := LinearMap.funLeft K K u
  have sur : Function.Surjective ⇑(ρ.comp (thin z).subtype) := by
    intro w
    have hh (x : Y) : ∃ f ∈ V, ∀ y, f (u y) = if x = y then 1 else 0 := by
      obtain ⟨f, hf, he, hz⟩ := hat x (univ.erase x) (notMem_erase _ _)
      refine ⟨f, hf, fun y => ?_⟩
      split_ifs with h
      · exact h ▸ he
      · exact hz _ (mem_erase.mpr ⟨Ne.symm h, mem_univ _⟩)
    choose f hf he using hh
    obtain ⟨g, hg, h⟩ := along_iff.mp (V.sum_mem (t := univ)
      (f := fun x => w x • f x) fun x _ => V.smul_mem _ (hf x))
    refine ⟨⟨g, hg⟩, ?_⟩
    ext y
    change g (u y) = _
    rw [h, Finset.sum_apply]
    simp [he]
  let T := Fintype.linearCombination K (fun s : Finset ι => ∏ i ∈ s, z i)
  have ss : Function.Surjective ⇑(ρ.comp T) := by
    intro w
    obtain ⟨⟨g, hg⟩, h⟩ := sur w
    unfold thin at hg
    rw [← Fintype.range_linearCombination] at hg
    obtain ⟨v, rfl⟩ := hg
    exact ⟨v, h⟩
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_surjective ss

end Erdos749.Orchard
