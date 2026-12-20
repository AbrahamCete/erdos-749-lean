import Erdos749.JettyFocus

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Jetty
open Trellis Harbor Splice Timber

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}
variable {L Q C : ℕ} {u v : Bool} {P : Shell n k} {R : Shell l j}
variable {U V : Word n} {Y : Finset ℕ}

variable {K : ℕ → ℕ}
variable {F : Fleet K} {z : Word n}

abbrev Taps := Fin 2 × Ports × Ports

lemma taps_card : Fintype.card Taps = 32 := by simp [Taps,Ports]

def views (F : Fleet K) (n a b : ℕ) (θ : Focus n b) (δ : Word n) (e : Taps) :=
  distinct F n a b (θ.2 - mask n b δ.val - e.1.val)

def aim (n b : ℕ) (θ : Focus n b) (δ : Word n) (e : Taps) :=
  θ.1 - (lane n).front δ.val - (lane n).offset e.2.1 - (lane n).offset e.2.2

def winners (F : Fleet K) (n a b : ℕ) (θ : Focus n b) (δ : Word n)
    (A : Finset (Word (lane n).width)) :=
  univ.biUnion fun e : Taps => meet (views F n a b θ δ e) A (aim n b θ δ e)

lemma win_size (F : Fleet K) (n a b : ℕ) (θ : Focus n b) (δ : Word n)
    (A : Finset (Word (lane n).width)) :
    (winners F n a b θ δ A).card ≤
      ∑ e, mixed (views F n a b θ δ e) A (aim n b θ δ e) :=
  card_biUnion_le

lemma win_mem (hn : Mature n) (hF : earlier L F n)
    {α : Tags k} (hy : y ∈ single F P a b z α) :
    (lane n).front y ∈ winners F n a b (focus n b z.val) (P.φ α) (P.core α) := by
  let V := z-P.φ α
  have hr : V-y ∈ P.raw (fabric n) α := raw_link (mem_filter.mp hy).2
  have hm := distinct_mem hn hF (single_old hy) (agrees_of hr)
  have he : (V.val:Word n)+(P.φ α).val = (z.val:Word n) := by
    simp [V]
  obtain ⟨e,he₂,he'⟩ := cut_sum (lane n).right he (base n b)
  obtain ⟨p,hp⟩ := (lane n).front_sum he
  obtain ⟨q,hq⟩ := (lane n).front_sum (sum_val V y)
  refine mem_biUnion.mpr ⟨(⟨e,he₂⟩,p,q),mem_univ _,mem_meet.mpr ⟨?_,?_⟩⟩
  · have hh : mask n b z.val - mask n b (P.φ α).val - e = mask n b V.val := by
      unfold mask Shape depth
      rw [← he',sub_right_comm,add_sub_cancel_right,add_sub_cancel_right]
    simp only [views,focus,hh]
    exact hm
  · have hh : (lane n).front z.val - (lane n).front (P.φ α).val -
        (lane n).offset p - (lane n).offset q - (lane n).front y =
        (lane n).front (V-y).val := by
      rw [eq_sub_iff_add_eq.mp hp |>.symm,eq_sub_iff_add_eq.mp hq |>.symm]
      abel
    simp only [aim,focus,hh]
    exact ((lane n).mem_deck.mp hr).1

def volume (F : Fleet K) (P : Shell n k) (a b : ℕ) (θ : Focus n b) :=
  ∑ α, (winners F n a b θ (P.φ α) (P.core α)).card

lemma traffic_bound (hn : Mature n) (hF : earlier L F n)
    (ht : Unroll n a b d) (P : Shell n k) (z : Word n) :
    (traffic F P a b z).card ≤ volume F P a b (focus n b z.val) * (36992*L*d) := by
  unfold volume
  rw [sum_mul]
  exact (traffic_size ..).trans (sum_le_sum fun i _ =>
    single_size hn hF ht i (fun _ hy => win_mem hn hF hy))


lemma volume_light {Ω : Type} [Fintype Ω] {b₀ M : ℝ} (hb : 0 < b₀)
    {f : Ω → Finset (Word (lane n).width)}
    (h : ∀ W ∈ options F n a b, ∀ t,
      Light (fun i => (mixed W (f i) t : ℝ)) b₀ M)
    (k : ℕ) (θ : Focus n b) :
    Light (fun w : Dice Ω n k =>
      (volume F (Splice.print (lane n) f w) a b θ : ℝ)) (32*b₀) (2*k*(32*M)) := by
  have ht : (Fintype.card Taps : ℝ) = 32 := by rw [taps_card];norm_num
  rw [← ht]
  apply layer_law hb (fun u i e w =>
    (mixed (views F n a b θ (u i) e) (f w) (aim n b θ (u i) e) : ℝ))
  · exact fun _ _ _ => h _ (offered ..) _
  · intro w
    refine ⟨by positivity,?_⟩
    unfold volume
    push_cast
    apply sum_le_sum
    intro i _
    exact_mod_cast win_size F n a b θ (w.2 i) (f (w.1 i))
  · exact fun _ _ _ _ => by positivity

end Erdos749.Jetty
