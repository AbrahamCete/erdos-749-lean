import Erdos749.TrellisChance

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Trellis

open scoped BigOperators
open Submodule Module Function
variable {K V W ι : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {k : ℕ}

lemma avg_onto [Fintype V] [Fintype W] (L : V →ₗ[K] W)
    (h : Surjective L) (g : W → ℝ) :
    (𝔼 x, g (L x)) = 𝔼 y, g y := by
  calc
    _ = 𝔼 y, 𝔼 x, g (y + L x) := by
      conv_lhs => rw [← Fintype.expect_const (ι := W) (𝔼 x, g (L x))]
      apply congrArg (Finset.expect univ)
      ext y
      obtain ⟨z, rfl⟩ := h y
      symm
      exact Fintype.expect_equiv (Equiv.addLeft z) _ _ fun x => by simp
    _ = 𝔼 y, g y := by
      rw [avg_comm]
      have hh (x : V) : (𝔼 y, g (y + L x)) = 𝔼 y, g y :=
        Fintype.expect_equiv (Equiv.addRight (L x)) _ _ fun _ => rfl
      simp only [hh, Fintype.expect_const]

lemma prob_onto [Fintype V] [Fintype W] (L : V →ₗ[K] W)
    (h : Surjective L) (p : W → Prop) :
    prob (fun x => p (L x)) = prob p := avg_onto L h (fun y => tick (p y))

lemma prescribe (x : ι → V) (hx : LinearIndependent K x) (y : ι → V) :
    ∃ G : V →ₗ[K] V, ∀ i, G (x i) = y i := by
  let b := Basis.span hx
  obtain ⟨G, hG⟩ := LinearMap.exists_extend (b.constr K y)
  refine ⟨G, fun i => ?_⟩
  have he := DFunLike.congr_fun hG (b i)
  rw [Basis.constr_basis, LinearMap.comp_apply] at he
  simpa only [b, Basis.span_apply, subtype_apply] using he

def atTuple (L : V →ₗ[K] W) (x : ι → V) :
    (V →ₗ[K] V) →ₗ[K] (ι → W) where
  toFun G i := L (G (x i))
  map_add' G F := by ext; simp
  map_smul' c G := by ext; simp

lemma tuple_onto (L : V →ₗ[K] W) (hL : Surjective L) {x : ι → V}
    (hx : LinearIndependent K x) : Surjective (atTuple L x) := by
  intro y
  choose v hv using fun i => hL (y i)
  obtain ⟨G, hG⟩ := prescribe x hx v
  exact ⟨G, funext fun i => (congrArg L (hG i)).trans (hv i)⟩

variable [Fintype (V →ₗ[K] V)] [Fintype W]

lemma prob_single (L : V →ₗ[K] W) (hL : Surjective L) {x : V}
    (hx : x ≠ 0) (y : W) :
    prob (fun G : V →ₗ[K] V => L (G x) = y) = 1 / (Fintype.card W : ℝ) := by
  let M := (LinearMap.proj ()).comp (atTuple L (fun _ : Unit => x))
  have hm : Surjective M := by
    intro z
    obtain ⟨G, hG⟩ := tuple_onto L hL (show LinearIndependent K (fun _ : Unit => x)
      from linearIndependent_unique_iff.mpr hx) (fun _ => z)
    exact ⟨G, congrFun hG ()⟩
  change prob (fun G => M G = y) = _
  rw [prob_onto M hm (fun z => z = y), prob_count]
  have h : (univ.filter fun w : W => w = y) = {y} := by ext; simp
  rw [h, card_singleton, Nat.cast_one]

lemma tuple_same (L : V →ₗ[K] W) (hL : Surjective L) {x : Fin k → V}
    (hx : LinearIndependent K x) :
    prob (fun G : V →ₗ[K] V => ∃ z, ∀ i, L (G (x i)) = z) ≤
      (Fintype.card W : ℝ) / (Fintype.card W : ℝ)^k := by
  change prob (fun G => ∃ z, ∀ i, atTuple L x G i = z) ≤ _
  rw [prob_onto (atTuple L x) (tuple_onto L hL hx)
    (fun f => ∃ z, ∀ i, f i = z), prob_count, Fintype.card_pi_const, Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  refine le_trans ?_ ((card_image_le (s := univ) (f := fun z : W => fun _ : Fin k => z)).trans
    card_univ.le)
  apply card_le_card
  intro f hf
  simp only [mem_filter] at hf
  obtain ⟨z, hz⟩ := hf.2
  exact mem_image.mpr ⟨z, mem_univ _, (funext hz).symm⟩

end Erdos749.Trellis
