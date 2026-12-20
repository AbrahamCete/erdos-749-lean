import Erdos749.OrchardRadix

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Orchard

variable {c : Size} {S T : Stage c} {d b a i j k m r : ℕ} {l u v : Leaf}
variable {p : ℕ} [Fact p.Prime] {g : ℕ → ZMod p}
  {X Y W : Finset (Tape p)} {x y t : Tape p}
variable {τ σ : Tape p → Tape p}
variable {V : Finset (Tape p)}
variable {U : Finset (Stage c)} {f : Route c p} {e : ℕ}
variable {G N : ℕ}

structure Kit (c : Size) (p e : ℕ) [Fact p.Prime] where
  hp : 16 ≤ p
  tag : 2 * c.M * c.J ≤ p
  lo : 2 ^ e ≤ p
  hi : p ≤ 2 ^ (e + 2)
  g : ℕ → ZMod p
  curve : Curve c.D g
  X : Stage c → Finset (Tape p)
  colour : ∀ S, Palette g S.d c.J S.t (X S)

def cost (c : Size) := 16 + 2 * c.M * c.J + (budget c.D + 1) + pigment c.J

theorem kit (he : cost c ≤ e) : ∃ p : ℕ, ∃ _ : Fact p.Prime, Nonempty (Kit c p e) := by
  let p := Cascade.ambient e
  have hh := Cascade.ambient_bounds e
  have hp : cost c ≤ p := he.trans (Nat.lt_two_pow_self.le.trans
    ((Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)).trans hh.2.1.le))
  have hb : p ≤ 2 ^ (e + 2) := by
    have hu : 4 * p ≤ 2 ^ (e + 4) := hh.2.2
    rw [show e + 4 = e + 2 + 2 by omega, pow_add _ (e + 2)] at hu
    omega
  have hf : Fact p.Prime := ⟨hh.1⟩
  have hp' : 2 ^ e ≤ p :=
    (Nat.le_mul_of_pos_left _ (show 0 < 2 by decide)).trans hh.2.1.le
  unfold cost at hp
  have hc := curve (D := c.D) (p := p) (by omega)
  obtain ⟨X, hx⟩ := hc.palettes (by omega) (J := c.J) (by omega) c.jp c.jD
  exact ⟨p, hf, ⟨⟨by omega, by omega, hp', hb, _, hc, fun S => X S.d S.t,
    fun S => hx S.d S.t S.dy S.dt⟩⟩⟩

namespace Kit

variable (q : Kit c p e)

def data (S : Stage c) := S.valid (q.X S)
def emit (f : Route c p) (S : Stage c) (x : Tape p) :=
  publish e S.n x (S.check q.g (f S) x)

def sequence (f : Route c p) (U : Finset (Stage c)) : Set ℕ :=
  {N | ∃ S ∈ U, ∃ x ∈ q.data S, N = q.emit f S x}

lemma member (hx : x ∈ q.data S) : x ∈ words p S.n := (Stage.valid_mem.mp hx).1

lemma emission (hf : Granted U q.g f) (hs : S ∈ U) (ht : T ∈ U)
    {u v : Tape p} (hx : x ∈ q.data S) (hy : y ∈ q.data T)
    (hu : u ∈ q.data S) (hv : v ∈ q.data T)
    (he : q.emit f S x + q.emit f T y = q.emit f S u + q.emit f T v) :
    x + y = u + v ∧
      S.check q.g (f S) x + T.check q.g (f T) y =
      S.check q.g (f S) u + T.check q.g (f T) v :=
  read_sums q.hi (q.member hx) (Stage.check_mem (hf.live _ hs) _ _)
    (q.member hy) (Stage.check_mem (hf.live _ ht) _ _)
    (q.member hu) (Stage.check_mem (hf.live _ hs) _ _)
    (q.member hv) (Stage.check_mem (hf.live _ ht) _ _) he

lemma emit_inj (hf : Granted U q.g f) (hs : S ∈ U) :
    Set.InjOn (q.emit f S) (q.data S) := by
  intro x hx y hy he
  exact add_right_cancel (q.emission hf hs hs hx hx hy hx (congrArg (· + q.emit f S x) he)).1

lemma count (hf : Granted U q.g f) (hs : S ∈ U) (hl : 2 ^ (bits e * S.n) ≤ N) :
    p ^ S.n ≤ p ^ (S.d + (c.m + 8)) * (Erdos749.box (q.sequence f U) N).card := by
  apply (Stage.volume (p := p) (by have := q.hp; omega) (q.colour S)).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn _ _ (q.emit_inj hf hs)
  intro x hx
  exact Erdos749.mem_box.mpr ⟨(publish_lt _ _ _ _).trans_le hl, S, hs, x, hx, rfl⟩

end Kit

end Erdos749.Orchard
