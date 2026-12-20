import Erdos749.SextetReserve

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Sextet

open Mosaic Quint Localize
variable {P X Y Z D A B U S T F J : V} {n i j k m N R L s : ℕ}
  {a : Coin} {δ σ K : ℝ} {C : Finset V}

  {b c : M} {τ ρ : ℝ}

lemma modest_of {G : Finset V} (ht : 0 < τ) (hk : 0 < K) {B : ℝ}
    (hh : 2*τ*|Mosaic.E a R S (poly a C b * poly a G c)| ≤
      K^7 * norm2 a C b + τ^2 * (K^7 * norm2 a G c))
    (hb : norm2 a C b ≤ τ^2*K^7*B) (hd : norm2 a G c ≤ K^7*B) :
    Mosaic.E a R S (poly a C b * poly a G c) ≤ τ*K^14*B := by
  apply (le_abs_self _).trans
  apply le_of_mul_le_mul_left _ (show 0 < 2*τ by positivity)
  refine hh.trans ((add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
      (by positivity)) (by positivity))).trans ?_)
  exact le_of_eq (by ring)

lemma Funded.modest {G : Finset V} (h : Funded a N R δ σ ρ K τ) (hs : range N ⊆ S)
    (hc : C ⊆ six N) (hg : G ⊆ six N) {B : ℝ} (hb : norm2 a C b ≤ τ^2*K^7*B)
    (hd : norm2 a G c ≤ K^7*B) :
    Mosaic.E a R S (poly a C b * poly a G c) ≤ τ*K^14*B :=
  modest_of h.pos h.size.kp (h.credit.modulus hs hc hg b c) hb hd

/-- For positivity on one block, the change of basis only needs a
bilinear estimate restricted to the faces of that same block. -/
lemma Rates.spend (h : Rates a N ρ K)
    (stock : Stock a 1 R δ σ) (room : 22 ≤ R) (pos : 0 < τ) (small : τ ≤ 1)
    (thin : ρ ≤ τ^2) (budget : 16*τ*K^24 ≤ δ^2)
    (hn : n < L)
    (hs : range N ⊆ range L) (hu : U ∈ six N) (b : M)
    (cost : ∀ C G, C ⊆ six N → G ⊆ six N →
      let c := change a (block N n U) b
      2*τ*|Mosaic.E a R (range L) (poly a C c * poly a G c)| ≤
        K^7 * norm2 a C c + τ^2 * (K^7 * norm2 a G c)) :
    2*τ*K^7*norm2 a (block N n U) (change a (block N n U) b) ≤
      Mosaic.E a R (range L) (poly a (block N n U) (change a (block N n U) b) ^ 2) := by
  let C := block N n U
  let G := six N \ C
  let c := change a C b
  let B := norm2 a C b
  let Q := poly a C c
  let T := poly a G c
  let Ψ := Mosaic.E a R (range L)
  have hc : C ⊆ six N := block_small _ _ _
  have hg : G ⊆ six N := sdiff_subset
  have hk := h.kp
  have ht := pos
  have hw : 0 ≤ B := norm2_nn a _ _
  have h1 : norm2 a C c ≤ K^7*B := by
    simpa only [one_mul] using h.transport (n := n) hu hc (Or.inr rfl) b
  have h2 : norm2 a G c ≤ τ^2*K^7*B := by
    apply (h.transport (n := n) hu hg (Or.inl ⟨rfl,sdiff_disjoint⟩) b).trans
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right thin (by positivity)) hw
  have h3 : norm2 a G c ≤ K^7*B := by
    apply h2.trans
    have hu := pow_le_one₀ ht.le small (n := 2)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by positivity) hu) hw
  have hm : Ψ (T * Q) ≤ τ*K^14*B := modest_of pos hk (cost G C hg hc) h2 h1
  have hp : Ψ (T * T) ≤ τ*K^14*B := modest_of pos hk (cost G G hg hg) h2 h3
  have he : raw C b = Q+T := centre_split a hc b
  have ha : 8*τ*K^14*B ≤ Ψ (raw C b ^ 2) := h.raw_square stock room pos budget hn hs hu b
  rw [he,sq,add_mul,mul_add,mul_add,mul_comm Q T,map_add,map_add,map_add] at ha
  change 2*τ*K^7*norm2 a C c ≤ Ψ (Q ^ 2)
  rw [sq]
  apply (mul_le_mul_of_nonneg_left h1 (by positivity)).trans
  linarith only [hm,hp,ha,show 0 ≤ τ*K^14*B by positivity]

lemma Funded.spend (h : Funded a N R δ σ ρ K τ) (hn : n < L)
    (hs : range N ⊆ range L) (hu : U ∈ six N) (b : M) :
    2*τ*K^7*norm2 a (block N n U) (change a (block N n U) b) ≤
      Mosaic.E a R (range L) (poly a (block N n U) (change a (block N n U) b) ^ 2) :=
  h.size.spend h.stock h.room h.pos h.small h.thin h.budget hn hs hu b
    fun _ _ hc hg => h.credit.modulus hs hc hg _ _

theorem Funded.coercive (h : Funded a N R δ σ ρ K τ) (hn : n < L)
    (hs : range N ⊆ range L) (hu : U ∈ six N) (c : M) :
    2*τ*K^7*norm2 a (block N n U) c ≤
      Mosaic.E a R (range L) (poly a (block N n U) c ^ 2) := by
  obtain ⟨b,hb⟩ := onto a (block N n U) c
  obtain ⟨he,hg⟩ := restrict a hb
  simpa only [he,hg] using h.spend hn hs hu b

theorem Funded.psd (h : Funded a N R δ σ ρ K τ) (b : M) :
    0 ≤ Mosaic.E a R (range N) (poly a (six N) b ^ 2) := by
  let L := 2*N+1
  have hs : range N ⊆ range L := range_mono (by unfold L;omega)
  have he : (fun F => (poly a (six N) b ^ 2) (range N ∩ F)) = poly a (six N) b ^ 2 := by
    ext F
    simp only [Pi.pow_apply,poly,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,wick]
    congr 1
    refine sum_congr rfl fun X hx => ?_
    congr 1
    refine prod_congr rfl fun i hi => ?_
    simp [bit,(small_iff.mp hx).1 hi]
  rw [← projective a hs,he]
  refine h.credit.assemble (by have := h.room;omega) hs ?_ b
  exact fun _ hn _ hu c => h.coercive hn hs hu c

/-- Global degree-six square positivity from completion and operator estimates. -/
theorem Funded.square_six (h : Funded a N R δ σ ρ K τ) {P : M}
    (hp : Exposure.Polynomial 6 N P) : 0 ≤ Mosaic.E a R (range N) (P^2) := by
  obtain ⟨b,hb⟩ := basis a hp
  have he : Mosaic.E a R (range N) (P^2) = Mosaic.E a R (range N) (poly a (six N) b ^ 2) :=
    Mosaic.cong a (fun F hF => by simp only [Pi.pow_apply,hb _ hF])
  rw [he]
  exact h.psd b

lemma Ready.modest {G : Finset V} (h : Ready a N R δ σ K τ) (hs : range N ⊆ S)
    (hc : C ⊆ six N) (hg : G ⊆ six N) {B : ℝ} (hb : norm2 a C b ≤ τ^2*K^7*B)
    (hd : norm2 a G c ≤ K^7*B) :
    Mosaic.E a R S (poly a C b * poly a G c) ≤ τ*K^14*B :=
  h.funded.modest hs hc hg hb hd

lemma Ready.spend (h : Ready a N R δ σ K τ) (hn : n < L)
    (hs : range N ⊆ range L) (hu : U ∈ six N) (b : M) :
    2*τ*K^7*norm2 a (block N n U) (change a (block N n U) b) ≤
      Mosaic.E a R (range L) (poly a (block N n U) (change a (block N n U) b) ^ 2) :=
  h.funded.spend hn hs hu b

theorem Ready.coercive (h : Ready a N R δ σ K τ) (hn : n < L)
    (hs : range N ⊆ range L) (hu : U ∈ six N) (c : M) :
    2*τ*K^7*norm2 a (block N n U) c ≤
      Mosaic.E a R (range L) (poly a (block N n U) c ^ 2) :=
  h.funded.coercive hn hs hu c

theorem Ready.psd (h : Ready a N R δ σ K τ) (b : M) :
    0 ≤ Mosaic.E a R (range N) (poly a (six N) b ^ 2) :=
  h.funded.psd b

theorem square_six (h : Ready a N R δ σ K τ) {P : M}
    (hp : Exposure.Polynomial 6 N P) : 0 ≤ Mosaic.E a R (range N) (P^2) :=
  h.funded.square_six hp

end Erdos749.Moment.Sextet
