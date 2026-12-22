import Erdos749.CedarAcross

open Finset Filter AdditiveCombinatorics Erdos749.Orchard Erdos749.Canopy
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Cedar

variable {c : Config} {S T : Shell c} {l u v : Leaf} {b' q q' w' : Rod} {U V : Bars}
  {a b d e f g h i j k m n r s t w x y z R H L N M : ℕ}

variable {p : ℕ} [Fact p.Prime] {X Y W : Finset (Tape p)}
  {α β : ZMod p} {D : ℕ} {x' y' : Tape p}

/-! A sheet is a set of linear coordinates diagonalizing the
unscaled checks. It is local in both inputs and outputs. -/

abbrev Form (p : ℕ) [Fact p.Prime] := Tape p → Sky p

def Local (l : Leaf) (f : Form p) := ∀ x y, l.take x = l.take y → f x = f y

lemma Local.grow {f : Form p} (h : Local l f) (hi : l.Inside u) : Local u f :=
  fun x y he => h x y (Leaf.take_ext.mpr (fun _ hx => Leaf.take_ext.mp he _ (hi.hit hx)))

structure Sheet (b : Rod) (l : Leaf) (Q : Tape p → Tape p) (F : Finset (Form p)) : Prop where
  div : b.size ∣ l.b
  count : F.card*b.size ≤ l.b
  localize : ∀ f ∈ F, Local l f
  sub : ∀ f ∈ F, ∀ x y, f (x-y) = f x - f y
  add : ∀ f ∈ F, ∀ x y, f (x+y) = f x + f y
  scalar : ∀ f ∈ F, ∀ (g : ZMod p) x, f (g • x) = prime p g * f x
  square : ∀ f ∈ F, ∀ x, f (Q x) = f x ^ 2
  exchange : ∀ {I : Type} (A : I → Tape p) (V : Submodule (Sky p) (I → Sky p)),
    Across b l A V ↔ ∀ f ∈ F, (fun i => f (A i)) ∈ V

variable {Q : Tape p → Tape p} {F G : Finset (Form p)}

lemma Sheet.empty (b : Rod) (a : ℕ) (Q : Tape p → Tape p) :
    Sheet b ⟨a,0⟩ Q ∅ := by
  refine ⟨dvd_zero _,by simp,by simp,by simp,by simp,by simp,by simp,?_⟩
  intro I A V; simp only [notMem_empty,IsEmpty.forall_iff,implies_true,iff_true]
  intro n hn _ hh
  change a ≤ n at hn
  change n+b.size ≤ a+0 at hh
  have := b.pos; omega

lemma Sheet.merge (hs : Sheet q l Q F) (ht : Sheet q u Q G) (h : Meets l u v) :
    Sheet q v Q (F ∪ G) := by
  refine ⟨h.size ▸ dvd_add hs.div ht.div,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [h.size]
    exact (Nat.mul_le_mul_right _ (card_union_le ..)).trans
      ((add_mul ..).le.trans (Nat.add_le_add hs.count ht.count))
  · intro f hf
    exact (mem_union.mp hf).elim (fun e => (hs.localize _ e).grow h.left)
      (fun e => (ht.localize _ e).grow h.right)
  · exact fun f hf => (mem_union.mp hf).elim (hs.sub f) (ht.sub f)
  · exact fun f hf => (mem_union.mp hf).elim (hs.add f) (ht.add f)
  · exact fun f hf => (mem_union.mp hf).elim (hs.scalar f) (ht.scalar f)
  · exact fun f hf => (mem_union.mp hf).elim (hs.square f) (ht.square f)
  · intro I A V
    rw [Across.paste h hs.div,hs.exchange,ht.exchange]
    exact forall_mem_union.symm

lemma Sheet.distinguish (h : Sheet q l Q F) (he : ∀ f ∈ F, f x' = f y') :
    l.take x' = l.take y' := by
  have hh : Across q l (fun _ : Unit => x'-y') ⊥ := by
    refine (h.exchange ..).mpr ?_
    intro f hf
    rw [Submodule.mem_bot]
    exact funext fun _ => by rw [h.sub _ hf,he f hf,sub_self];rfl
  exact Leaf.take_ext.mpr fun i hi => sub_eq_zero.mp (hh.vanish h.div () i hi)

def Chart (Q : Tape p → Tape p) (a : ℕ) (q : Rod) :=
  ∀ x, clip a q.size (Q x) = parabola q (clip a q.size x)

def eye (p : ℕ) [Fact p.Prime] (a : ℕ) (q b : Rod) (j : Fin q.size) : Form p :=
  fun x => conjugate q b j.val (clip a (q.join b).size x)

theorem Chart.sheet (h : Chart Q a (q.join b')) :
    Sheet b' ⟨a,(q.join b').size⟩ Q (univ.image (eye p a q b')) := by
  refine ⟨by rw [Rod.join_size]; exact dvd_mul_left _ _,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [Rod.join_size]
    exact Nat.mul_le_mul_right _ (card_image_le.trans (by simp))
  · intro f hf x y he
    obtain ⟨i,-,rfl⟩ := mem_image.mp hf
    change clip a (q.join b').size x = clip a (q.join b').size y at he
    rw [eye,he]; rfl
  · intro f hf x y
    obtain ⟨i,-,rfl⟩ := mem_image.mp hf
    simp only [eye,conjugate,clip_sub,scan_sub,map_sub]
  · intro f hf x y
    obtain ⟨i,-,rfl⟩ := mem_image.mp hf
    simp only [eye,conjugate,clip_add,scan_add,map_add]
  · intro f hf g x
    obtain ⟨i,-,rfl⟩ := mem_image.mp hf
    simp only [eye,conjugate,clip_smul,scan_smul,map_mul,prime_fixed]
  · intro f hf x
    obtain ⟨i,-,rfl⟩ := mem_image.mp hf
    simp only [eye,conjugate,h x,parabola_read,map_pow]
  · intro I A V
    rw [Across.joined]
    simp only [forall_mem_image,mem_univ,true_implies,eye]

end Erdos749.Cedar
