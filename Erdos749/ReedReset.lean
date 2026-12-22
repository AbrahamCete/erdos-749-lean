import Erdos749.ReedTier

/-! A reset may be applied repeatedly: the output is a fresh seed.
There is no bound here for a nonadjacent historical contact. -/

open Finset Polynomial
open scoped Classical
noncomputable section
namespace Erdos749.Reed

namespace Power

variable {B C : Bed} {f g : Word} {h j k n m w : ℕ} {A : Finset ℕ}
    {δ : ℝ} {K : Type*} [Field K] [Fintype K] {H : Place K h}

lemma land {R : Type*} [CommRing R] [Fintype R] {E : Word →+* R}
    (hk : 2048 ≤ k) (hB : Clean B) (D : Station (E.prod H.read) f)
    (hE : Safe (E.prod H.read) B) (hδ : deficit (R × K) ≤ δ)
    (hu : 2^(1002*k) ≤ f.natDegree) (hv : f.natDegree ≤ 2^(1002*(k+1)))
    (hq : Fintype.card K = 2^h) (ha : 256 * precision k ≤ h) (hw : w+w ≤ h) :
    ∃ b : Fin (width k) → R × K, Bright B k f δ (E.prod H.read) b ∧
      (∀ l ∈ tags (width k), (tag b l).2 ≠ 0) ∧
      Spaced H w (width k+3) (tags (width k)) (fun l => (tag (Prod.snd ∘ b) l)⁻¹) := by
  have ht := trials_full D hB hE hk hu hv
  have he : 0 < tolerance k δ := by
    unfold tolerance
    linarith [Scale.error_pos k,deficit_pos (R × K)]
  let π := (RingHom.snd R K).toAddMonoidHom
  have hp : Function.Surjective π := fun y => ⟨(0,y),rfl⟩
  have hb : 2*(labels k+labels k)+6 ≤ h := by unfold precision width at ha; omega
  obtain ⟨b,hb,hb'⟩ := bright_spaced H hq hb hw π hp stock_unit
    ((by positivity : (0:ℝ) < 2^k).trans_le ht) he
    ((miss ht).trans (by unfold tolerance; linarith))
  refine ⟨b,hb.le,?_,hb'⟩
  intro l hl
  have hn := hb'.nz l hl
  unfold width at l ⊢
  rw [second_tag]
  exact fun hz => hn (by change (tag (Prod.snd ∘ b) l)⁻¹ = 0; rw [hz,inv_zero])

theorem Seed.reset (W : Seed B j f n A δ)
    (hC : Clean C) (hBC : B ⊆ C) (hg : Irreducible g) (hb : g ∈ B) (hp : IsCoprime f g)
    (hm : n.Coprime (period g.natDegree)) (hj : j ≤ k)
    (hu : 2^(1002*k) ≤ (f*g).natDegree) (hv : (f*g).natDegree ≤ 2^(1002*(k+1)))
    (ha : 256 * precision k ≤ g.natDegree) (hh : g.natDegree ≤ 2^(507*k)) :
    ∃ X Y, Tier n (period g.natDegree) j k A X Y δ ∧
      Seed C k (f*g) (n * period g.natDegree) Y (δ + Scale.error g.natDegree) := by
  obtain ⟨R,_,_,E,c,a,D,hE,hδ,hA,rfl⟩ := W.model
  obtain ⟨K,_,_,H,D',⟨d⟩⟩ := field_chart hg
  have hH := field_safe D' hg hb
  have hT : Safe (E.prod H.read) C := by
    intro p hi hv
    have hn : p ∉ B := fun h => hv (hBC h)
    exact Prod.isUnit_iff.mpr ⟨hE _ hi hn,hH _ hi hn⟩
  have hΔ : deficit (R × K) ≤ δ + Scale.error g.natDegree :=
    (deficit_prod R K).trans (add_le_add hδ (field_deficit D'.volume).le)
  have he : H.read f ≠ 0 := by
    obtain ⟨a,b,he⟩ := hp
    intro hz
    have := congrArg H.read he
    simp [hz,(D'.kernel _).mpr dvd_rfl] at this
  have hw : f.natDegree/2+(f*g).natDegree/2-f.natDegree +
      (f.natDegree/2+(f*g).natDegree/2-f.natDegree) ≤ g.natDegree := by
    rw [natDegree_mul D.monic.ne_zero D'.monic.ne_zero]
    omega
  have hk := W.start.trans hj
  have D'' := D.append D' hp
  obtain ⟨b,hb,hn,hs⟩ := land hk hC D'' hT hΔ hu hv D'.volume ha hw
  obtain ⟨S,hS⟩ := high H D'.volume ha (prec_mono hj)
    (le_rfl : width k+1 ≤ precision k) D.monic he (by omega) hw
    (barn_packet B j _) (barn_packet C k _) hs
  rw [show (fun l => (tag (Prod.snd ∘ b) l)⁻¹) = fun l => (tag b l).2⁻¹ from
    funext fun l => congrArg Inv.inv (second_tag b l).symm] at hS
  exact ⟨_,_,tier c d hm D hH hA hj hk hh W.panel hn hS,
    hk,R × K,inferInstance,inferInstance,E.prod H.read,c.stack d hm,b,D'',hT,hΔ,hb,rfl⟩

end Power

end Erdos749.Reed
