import Erdos749.ReefWindow

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Reef
open Coral Orchard

open Trellis (Bound mixed meet mem_meet)
open Trident (spreadBy)
open Page (Covers)

variable {a b d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

variable {ρ : Fin n → ℕ} {U : Bool → Fin n → Finset ℕ}
  {I : Finset (Fin n)} {e : Fin n → ℕ} {b : Bool}

def Pin (ρ : Fin n → ℕ) (I : Finset (Fin n)) (e : Fin n → ℕ) (D : ℕ) :=
  ∀ i ∈ I, ∀ x y, weight ρ (bump I e) i * x ≡ weight ρ (bump I e) i * y [MOD ρ i] →
    D*x ≡ D*y [MOD ρ i]

def Narrow (ρ : Fin n → ℕ) (U : Bool → Fin n → Finset ℕ) (D : ℕ) :=
  ∀ b i, Window (ρ i) D (U b i)

lemma Pin.exact_sum (h : Pin ρ I e D) (hw : Narrow ρ U D) (hd : 0 < D)
    {x y z u : Fin n → ℕ} (hx : ∀ i, x i ∈ slice U I b i)
    (hy : ∀ i, y i ∈ slice U I b i) (hz : ∀ i, z i ∈ slice U I b i)
    (hu : ∀ i, u i ∈ slice U I b i)
    (he : press ρ (bump I e) x + press ρ (bump I e) y ≡
          press ρ (bump I e) z + press ρ (bump I e) u [MOD circumference ρ I])
    (i : Fin n) : x i + y i = z i + u i := by
  specialize hx i
  specialize hy i
  specialize hz i
  specialize hu i
  by_cases hi : i ∈ I
  · simp only [slice,hi,↓reduceIte] at hx hy hz hu
    apply (hw b i).precise hd hx hy hz hu
    apply h i hi
    rw [mul_add,mul_add]
    exact ((press_coord ρ I e hi x).add (press_coord ρ I e hi y)).symm.trans
      ((he.of_dvd (circumference_div ρ I hi)).trans
        ((press_coord ρ I e hi z).add (press_coord ρ I e hi u)))
  · simp [slice,hi] at hx hy hz hu
    rw [hx,hy,hz,hu]

lemma Pin.unique (h : Pin ρ I e D) (hw : Narrow ρ U D) (hd : 0 < D)
    {x y : Fin n → ℕ} (hx : ∀ i, x i ∈ slice U I b i)
    (hy : ∀ i, y i ∈ slice U I b i)
    (he : press ρ (bump I e) x ≡ press ρ (bump I e) y [MOD circumference ρ I]) :
    x = y := by
  ext i
  exact Nat.add_right_cancel (h.exact_sum hw hd hx hx hy hx (he.add_right _) i)

theorem Pin.separate (h : Pin ρ I e D) (hw : Narrow ρ U D) (hd : 0 < D)
    (b : Bool) : Separate (circumference ρ I) (leg ρ U I e b) := by
  intro x hx y hy he
  obtain ⟨x,hx',rfl⟩ := (leg_mem ..).mp hx
  obtain ⟨y,hy',rfl⟩ := (leg_mem ..).mp hy
  rw [h.unique hw hd hx' hy' he]

theorem Pin.volume (h : Pin ρ I e D) (hw : Narrow ρ U D) (hd : 0 < D)
    (b : Bool) : (leg ρ U I e b).card = ∏ i ∈ I, (U b i).card := by
  rw [leg,card_image_of_injOn,Fintype.card_piFinset]
  · simp [slice,apply_ite Finset.card,prod_ite_mem]
  intro x hx y hy he
  exact h.unique hw hd (Fintype.mem_piFinset.mp hx) (Fintype.mem_piFinset.mp hy)
    (he ▸ Nat.ModEq.refl _)

theorem Pin.rich (h : Pin ρ I e D) (hw : Narrow ρ U D) (hd : 0 < D)
    (hr : ∀ b i, Rich (ρ i) (U b i) K) (hk : 0 < K) (b : Bool) :
    Rich (circumference ρ I) (leg ρ U I e b) (K^n) := by
  rw [Rich,h.volume hw hd b]
  apply le_trans (prod_le_prod (s := I) (fun i _ => hr b i))
  rw [prod_mul_distrib,prod_const,prod_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ((card_le_univ I).trans_eq
    (Fintype.card_fin n)))

/-- Once a target has one witness, all digit sums of all its witnesses
are fixed as integers, even if the labeled radii are not coprime. -/
theorem Pin.calm (h : Pin ρ I e D) (hw : Narrow ρ U D) (hd : 0 < D)
    (hc : ∀ b i, Calm (ρ i) (U b i) (U b i) B) (hb : 0 < B) (b : Bool) :
    Calm (circumference ρ I) (leg ρ U I e b) (leg ρ U I e b) (B^n) := by
  intro T
  by_cases hn : (receipts (circumference ρ I) (leg ρ U I e b) (leg ρ U I e b) T).Nonempty
  · obtain ⟨z,hz⟩ := hn
    obtain ⟨⟨ha,hc'⟩,he⟩ := receipts_mem.mp hz
    obtain ⟨x,hx,hx'⟩ := (leg_mem ..).mp ha
    obtain ⟨y,hy,hy'⟩ := (leg_mem ..).mp hc'
    rw [←hx',←hy'] at he
    let V i := receipts (ρ i) (slice U I b i) (slice U I b i) (x i + y i)
    let pair (f : Fin n → ℕ × ℕ) :=
      (press ρ (bump I e) (fun i => (f i).1), press ρ (bump I e) (fun i => (f i).2))
    have cap (i : Fin n) : (V i).card ≤ B := by
      by_cases hi : i ∈ I
      · simpa only [V,slice,hi,↓reduceIte] using hc b i (x i+y i)
      · exact le_trans (card_filter_le ..) (by simp [slice,hi]; exact hb)
    have incl : receipts (circumference ρ I) (leg ρ U I e b) (leg ρ U I e b) T ⊆
        (Fintype.piFinset V).image pair := by
      intro a ha'
      obtain ⟨⟨h1,h2⟩,he'⟩ := receipts_mem.mp ha'
      obtain ⟨u,hu,hu'⟩ := (leg_mem ..).mp h1
      obtain ⟨v,hv,hv'⟩ := (leg_mem ..).mp h2
      rw [←hu',←hv'] at he'
      refine mem_image.mpr ⟨fun i => (u i,v i),Fintype.mem_piFinset.mpr ?_,
        Prod.ext hu' hv'⟩
      intro i
      exact receipts_mem.mpr ⟨⟨hu i,hv i⟩,by
        change u i + v i ≡ _ [MOD _]
        rw [h.exact_sum hw hd hu hv hx hy (he'.trans he.symm) i]⟩
    refine (card_le_card incl).trans (card_image_le.trans ?_)
    rw [Fintype.card_piFinset]
    exact (prod_le_prod (fun i _ => cap i)).trans_eq (by simp)
  · rw [not_nonempty_iff_eq_empty.mp hn]; simp

end Erdos749.Reef
