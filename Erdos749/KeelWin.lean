import Erdos749.KeelFocus

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Keel
open Trellis Harbor Splice Timber Page

open scoped BigOperators
open Function
variable {a b c d e f g i j k l m n p q r s t u v w x y z L Q C : ℕ}


open Jetty (Ready Near indices index_mem pivot pivot_good crossing gate rung stop hops firstTilt
  laterTilt priceFactor chance charge toll levy)

variable {P : Plate n} {R : Plate l} {F : Fleet}
  {U V : Word n} {iₙ : Mark n} {jₗ : Mark l} {Y : Finset ℕ}
open Jetty (sum_val unique_residue lift_fibre)
variable {B b₀ : ℝ} {z : Word n}
variable {W : Zone}
open Jetty (fill fill_eq)

def aim (n : ℕ) (θ : Focus n W) (e : Ports) := θ.1 - (lane n).offset e

def winners (F : Fleet) (W : Zone) (i : Mark n) (θ : Focus n W)
    (A : Finset (Word (lane n).width)) :=
  univ.biUnion fun e : Ports => meet (distinct F W i θ.2) A (aim n θ e)

lemma win_size (F : Fleet) (W : Zone) (i : Mark n) (θ : Focus n W)
    (A : Finset (Word (lane n).width)) :
    (winners F W i θ A).card ≤ ∑ e, mixed (distinct F W i θ.2) A (aim n θ e) :=
  card_biUnion_le

lemma win_mem (hn : Mature n) (hF : earlier L F n)
    (ht : Good n W) (hy : y ∈ single F P W z iₙ) :
    (lane n).front y ∈ winners F W iₙ (focus n W z.val) (P iₙ) := by
  have hr : z-y ∈ launch P iₙ := (mem_filter.mp hy).2
  have hm := distinct_mem hn hF ht (single_old hy) (agrees_of (P := P) hr)
  obtain ⟨q,hq⟩ := (lane n).front_sum (sum_val z y)
  refine mem_biUnion.mpr ⟨q,mem_univ _,mem_meet.mpr ⟨hm,?_⟩⟩
  have hh : (lane n).front z.val - (lane n).offset q - (lane n).front y =
      (lane n).front (z-y).val := by rw [← hq,add_sub_cancel_right]
  simp only [aim,focus,hh]
  exact ((lane n).mem_deck.mp hr).1

def volume (F : Fleet) (P : Plate n) (W : Zone) (θ : Focus n W) :=
  ∑ α, (winners F W α θ (P α)).card

lemma traffic_bound (hn : Mature n) (hF : earlier L F n)
    (ht : Good n W) (P : Plate n) (z : Word n) :
    (traffic F P W z).card ≤ volume F P W (focus n W z.val) * (36992*L*W.turn) := by
  unfold volume
  rw [sum_mul]
  exact (traffic_size ..).trans (sum_le_sum fun i _ =>
    single_size hn hF ht i (fun _ hy => win_mem hn hF ht hy))

lemma volume_light {Ω : Type} [Fintype Ω] {M : ℝ} (hb : 0 < b₀)
    {f : Ω → Finset (Word (lane n).width)}
    (h : ∀ A ∈ options F n W, ∀ t,
      Light (fun i => (mixed A (f i) t : ℝ)) b₀ M)
    (θ : Focus n W) :
    Light (fun w : Mark n → Ω =>
      (volume F (f ∘ w) W θ : ℝ)) (4*b₀) (2*copies n*(4*M)) := by
  have ht : (Fintype.card Ports : ℝ) = 4 := by rw [port_card];norm_num
  rw [← ht]
  apply layer_law hb (fun i e w =>
    (mixed (distinct F W i θ.2) (f w) (aim n θ e) : ℝ))
  · exact fun _ _ => h _ (offered ..) _
  · intro w
    refine ⟨by positivity,?_⟩
    unfold volume
    push_cast
    apply sum_le_sum
    intro i _
    exact_mod_cast win_size F W i θ (f (w i))
  · exact fun _ _ _ => by positivity

end Erdos749.Keel
