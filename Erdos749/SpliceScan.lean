import Erdos749.SplicePeak
import Erdos749.SpliceMass

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Splice
open Trellis Harbor

open scoped BigOperators
open Function
variable {a b c d e i j k l m n p q r s t u v w x y z : ℕ}

variable {D : Lane n} {P : Packet D k} {S : Bands D} {α : Tags k}
variable {Ω Γ I : Type} [Fintype Ω] {b₀ u₀ : ℝ} {f : Ω → Finset (Word D.width)}
variable {B : ℝ} {L : ℕ} {W : Finset (Word D.width)}

def probe (D : Lane n) (b : ℕ) (Y : Finset (Word (n-b))) := D.cage b {0} {0} Y

def calls (D : Lane n) (b U V : ℕ) (e : Fin 2 × Ports) :=
  D.aim b (U:Word D.a) (cut D.b b U) (cut b n V - (e.1.val:Word (n-b))) e.2

def scan (P : Packet D k) (b : ℕ) (Y : Finset (Word (n-b))) (U V : ℕ) :=
  P.batch (probe D b Y) (calls D b U V)

lemma cut_empty (b x y : ℕ) : cut b b x = cut b b y := by
  unfold cut
  rw [ZMod.natCast_eq_natCast_iff', Nat.sub_self, pow_zero, Nat.mod_one, Nat.mod_one]

lemma scan_mem (hb : D.b ≤ b) (hu : b ≤ n) {Y : Finset (Word (n-b))}
    {i : Tags k} (ht : (i,D.front y) ∈ P.tickets)
    (ha : D.a ≤ a) (hc : b ≤ a ∨ b = D.b)
    {U V : ℕ} (h : (y:Word a) = (U:Word a))
    (hk : n ≤ l) (hv : (x:Word l) + y = V) (hy : cut b n x ∈ Y) :
    (i,D.front y) ∈ scan P b Y U V := by
  obtain ⟨e,he,hz⟩ := cut_sum hk hv b
  have hh : cut D.b b y = cut D.b b U := by
    rcases hc with hw|hw
    · exact prefix_cut hw h
    · subst b; exact cut_empty ..
  have h₁ : (U:Word D.a)-D.low (D.front y) ∈ ({0} : Finset _) := by
    rw [D.low_val, cast_down ha h, sub_self]
    exact mem_singleton_self _
  have h₂ : cut D.b b U-D.mid b (D.front y) ∈ ({0} : Finset _) := by
    rw [D.mid_val hu, hh, sub_self]
    exact mem_singleton_self _
  have h₃ : cut b n V-(e:Word (n-b))-D.endAt b (D.front y) ∈ Y := by
    rw [D.end_val hb hu, ← hz,add_sub_cancel_right,add_sub_cancel_right]
    exact hy
  obtain ⟨p,hp⟩ := D.aimed hb hu h₁ h₂ h₃
  exact Packet.batch_mem ht ⟨(⟨e,he⟩,p),hp⟩

lemma probe_size (hb : D.b ≤ b) (hu : b ≤ n) {Y : Finset (Word (n-b))}
    (hy : Y.card ≤ 2^(n-b+D.a/2)) :
    (probe D b Y).card ≤ 2^(D.width-D.a/2) := by
  rw [probe, D.cage_size hb hu, card_singleton,card_singleton,one_mul,one_mul]
  exact hy.trans (Nat.pow_le_pow_right (by decide) (by unfold Lane.width; omega))

lemma scan_light (hb : 0 < b₀) {Y : Finset (Word (n-b))}
    (h : ∀ t, Light (fun i => (mixed (probe D b Y) (f i) t : ℝ)) b₀ u₀)
    (U V : ℕ) :
    Light (fun w : Dice Ω n k => (scan (print D f w) b Y U V).card)
      (32*b₀) (64*k*u₀) := by
  have ht := batch_light (k := k) hb h (calls D b U V)
  rw [Fintype.card_prod, port_card, Fintype.card_fin] at ht
  push_cast at ht
  rw [show 32*b₀ = 8*(4*b₀) by ring, show 64*k*u₀ = 8*(2*k*(4*u₀)) by ring]
  exact ht

end Erdos749.Splice
