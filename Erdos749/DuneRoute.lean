import Erdos749.DuneEnsemble

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Dune
open Trellis Trident
open Beacon (wing wing_sub wings wing_size slice slice_sub slice_size code_size code_ship
  garage mass_bound factor Mark pencil)
open Function
open Packets.Lift (Slopes)


variable {a b c d h i j k l m n p r s t u v w B D E K L R M N : ℕ}

open Real (log)
variable {I J Q V Ω : Type} [Fintype I] [Fintype J] [Fintype Q] [Fintype Ω]
  [AddCommGroup V] {b B : ℝ} {C H : ℕ} [NeZero N]
  {A : Finset (Finset (ZMod N))}

omit [Fintype I] [Fintype Ω] [NeZero N] in
lemma adapt {f : Ω → Finset V} {g : Bool → Ω → Finset V} (h : Mark f g N C H) (u : I → Ω) :
    Mark (f ∘ u) (fun e => g e ∘ u) N C H :=
  ⟨fun i j => h.cover (u i) (u j),fun i j => h.cap (u i) (u j),
    fun e i => h.inside e (u i),fun e i => h.mass e (u i),fun i j => h.opposite (u i) (u j)⟩

theorem Source.route (h : Source C H b B) (hm : 100000000 ≤ m) (hl : 4^m ≤ N)
    (hu : N ≤ 4^(m+1)) (ha : Sized m A ∅) (P : Program A Q J I)
    (D : Q → ℝ) (hd : ∀ q, 0 < D q) (hs : ∀ q, P.need m q ≤ D q) :
    ∃ (F : J × I → Finset (ZMod N)) (g : Bool → J × I → Finset (ZMod N)),
      Mark F g N C H ∧ ∀ q, Beacon.tilt m (D q) * P.hitsAt q (fun j i => F (j,i)) ≤
        b*log (Fintype.card Q) + B*(m+D q) := by
  obtain ⟨Ω,inst,ne,f,g,hf,hg⟩ := h.supply m N hm hl hu A ha
  obtain ⟨w,hw⟩ := P.bargain (b:=b) (B:=B) (f:=f) hg h.bpos h.Bpos D hd hs
  let v (p : J × I) := w p.1 p.2
  exact ⟨f ∘ v,fun e => g e ∘ v,adapt hf v,hw⟩

/-- Sublinear overlap, even between exponentially many ticket requests.
There is no bound on either the number or the sizes of the mask lists. -/
theorem Source.rate (h : Source C H b B) (hm : 100000000 ≤ m) (hl : 4^m ≤ N)
    (hu : N ≤ 4^(m+1)) (ha : Sized m A ∅) (P : Program A Q J I)
    (hr : 1 ≤ r) (ht : log (Fintype.card Q) ≤ k*m)
    (hs : ∀ q, P.need m q ^ r ≤ (m : ℝ)^(r-1)) :
    ∃ (F : J × I → Finset (ZMod N)) (g : Bool → J × I → Finset (ZMod N)),
      Mark F g N C H ∧ ∀ q, log m * P.hitsAt q (fun j i => F (j,i)) ≤
        (b*k+2*B)*r*m := by
  let D (q : Q) := max 1 (P.need m q)
  have hd (q : Q) : 0 < D q := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨F,g,hf,hg⟩ := h.route hm hl hu ha P D hd (fun _ => le_max_right ..)
  refine ⟨F,g,hf,fun q => ?_⟩
  have he : D q ^ r ≤ (m : ℝ)^(r-1) := by
    unfold D
    rw [max_def]
    split
    · exact hs q
    · rw [one_pow]; exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ m by omega))
  obtain ⟨hh,hj⟩ := Beacon.discount (by omega) hr (hd q) he
  calc
    _ ≤ (r*Beacon.tilt m (D q)) * P.hitsAt q (fun j i => F (j,i)) :=
      mul_le_mul_of_nonneg_right hj (by positivity)
    _ ≤ (r:ℝ)*(b*(k*m)+B*(m+m)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ((hg q).trans (add_le_add
        (mul_le_mul_of_nonneg_left ht h.bpos.le)
        (mul_le_mul_of_nonneg_left (add_le_add_right hh _) h.Bpos.le))) (by positivity)
    _ = _ := by ring

end Erdos749.Dune
