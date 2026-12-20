import Erdos749.MosaicFifth
import Erdos749.MosaicScale

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Mosaic

/-!
Coherent laws of *unbounded prescribed finite order* at a fixed
representation cap. The profile, and in particular the onset of the
small mean hole bound, can depend on that order.
-/

open Exposure
variable {a : Coin} {δ σ η : ℝ} {T X D F G B : V} {s d R L n N : ℕ}
    {h : ℕ → ℝ} {ψ : M →ₗ[ℝ] ℝ}

structure Level (s d L : ℕ) (h : ℕ → ℝ) (ψ : M →ₗ[ℝ] ℝ) : Prop
    extends Shield.Level L h ψ where
  quint : ∀ {f}, Quint.Cone L f → 0 ≤ ψ f
  support : ∀ {f g : M}, (∀ F, Allowed L F → f F = g F) → ψ f = ψ g
  actual : ∀ n < L, 0 ≤ ψ (Exposure.miss n) ∧ ψ (Exposure.miss n) ≤ h n
  patch : ∀ T ⊆ range L, T.card ≤ s → ∀ B ⊆ range L, B.card ≤ d →
    ∃ v : Draw V, v.On (Allowed L) ∧ ∀ f, Observes L T B f → ψ f = v.E f

lemma Stock.level (ha : Stock a s R δ σ) (hr : 10 ≤ R) (hd : d+17*s ≤ R) (L) :
    Level s d L (Shield.slack a δ) (E a R (range L)) := by
  have hc : 8 ≤ R := by omega
  refine ⟨(like a hc L).shield ha.toControl,inherit_quint ha.toControl hr,fun hg => restrict a (fun F hF hs => hg F ⟨hF,hs⟩),
    ?_,fun T ht hs B hb hg => ha.joint ht hs hb (by omega)⟩
  intro n hn
  rw [same_hole a hc]
  exact (ha.toControl.level L).hole hn

lemma Level.five (hp : Level s d L h ψ) {P} (hf : Exposure.Polynomial 5 L P) :
    0 ≤ ψ (P^2) := hp.quint (.square hf)

def Projective (ω : ℕ → M →ₗ[ℝ] ℝ) :=
  ∀ L N, L ≤ N → ∀ f : M, ω N (fun F => f (range L ∩ F)) = ω L f

/-- One hierarchy per s,d serves *all* horizons. The cost
is below ηN from an explicit onset C·B^s·(d+17s+9)^2. -/
theorem growing (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∃ B : ℝ, 1 < B ∧ ∀ s d : ℕ,
      ∃ (h : ℕ → ℝ) (ω : ℕ → M →ₗ[ℝ] ℝ), Projective ω ∧
        (∀ L, Level s d L h (ω L)) ∧ ∀ N : ℕ, C*B^s*(d+17*s+9:ℝ)^2 ≤ N →
          ∑ n ∈ range N, h n < η*N := by
  obtain ⟨C,hC,B,hB,h⟩ := supply hη
  refine ⟨4*C,by positivity,B,hB,fun s d => ?_⟩
  obtain ⟨δ,_,a,ha,he⟩ := h s (d+17*s+10)
  refine ⟨Shield.slack a δ,fun L => E a (d+17*s+10) (range L),?_,
    ha.level (by omega) (by omega),fun N hN => he N ?_⟩
  · exact fun _ _ h _ => projective a (range_mono h) _
  push_cast
  refine le_trans ?_ hN
  have hb : 0 < B := by linarith
  have he : (d+17*s+10+1:ℝ)^2 ≤ 4*(d+17*s+9:ℝ)^2 := by
    nlinarith [show (0:ℝ) ≤ d+17*s by positivity]
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ C*B^s)).trans_eq (by ring)

theorem feasible (s d : ℕ) (hη : 0 < η) :
    ∃ (h : ℕ → ℝ) (ω : ℕ → M →ₗ[ℝ] ℝ), Projective ω ∧
      (∀ L, Level s d L h (ω L)) ∧ ∀ᶠ N in atTop, ∑ n ∈ range N, h n < η*N := by
  obtain ⟨C,_,B,_,g⟩ := growing hη
  obtain ⟨h,ω,hω,hp,hc⟩ := g s d
  exact ⟨h,ω,hω,hp,(tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (C*B^s*(d+17*s+9:ℝ)^2))).mono hc⟩

lemma Observes.hole (hn : n ∈ T) : Observes L T B (Exposure.miss n) := by
  intro F G _ _ _ hg
  have he := congrArg card (hg n hn)
  rw [Quint.reps_card,Quint.reps_card] at he
  rw [Exposure.miss,Exposure.miss,he]

lemma Level.local_laws (hp : Level s d L h ψ) (ht : T ⊆ range L)
    (hs : T.card ≤ s) (hb : B ⊆ range L) (hd : B.card ≤ d) :
    ∃ v : Draw V, v.On (Allowed L) ∧ (∀ f, Observes L T B f → ψ f = v.E f) ∧
      ∀ n ∈ T, v.E (Exposure.miss n) ≤ h n := by
  obtain ⟨v,hv,he⟩ := hp.patch T ht hs B hb hd
  refine ⟨v,hv,he,fun n hn => ?_⟩
  rw [← he _ (Observes.hole hn)]
  exact (hp.actual n (mem_range.mp (ht hn))).2

/-- All the local probability laws can be chosen at once. They agree
on every common observable, including observations restricted to a
smaller horizon. The signed functional is the common extension. -/
theorem coherent (s d : ℕ) (hη : 0 < η) :
    ∃ (h : ℕ → ℝ) (ω : ℕ → M →ₗ[ℝ] ℝ) (v : ℕ → V → V → Draw V),
      Projective ω ∧ (∀ L, Level s d L h (ω L)) ∧
      (∀ L T, T ⊆ range L → T.card ≤ s → ∀ B ⊆ range L, B.card ≤ d →
        (v L T B).On (Allowed L) ∧
        (∀ f, Observes L T B f → ω L f = (v L T B).E f) ∧
        ∀ n ∈ T, (v L T B).E (Exposure.miss n) ≤ h n) ∧
      ∀ᶠ N in atTop, ∑ n ∈ range N, h n < η*N := by
  obtain ⟨h,ω,hω,hp,hc⟩ := feasible s d hη
  have : Nonempty (Draw V) := ⟨Draw.point ∅⟩
  choose! v hv using (fun L T (ht : T ⊆ range L) (hs : T.card ≤ s)
    B (hb : B ⊆ range L) (hd : B.card ≤ d) => (hp L).local_laws ht hs hb hd)
  exact ⟨h,ω,v,hω,hp,hv,hc⟩

end Erdos749.Moment.Mosaic
