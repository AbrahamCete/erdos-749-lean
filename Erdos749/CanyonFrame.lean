import Erdos749.CanyonQuay

open Finset Filter AdditiveCombinatorics
open scoped Classical Pointwise Topology BigOperators
noncomputable section
namespace Erdos749.Canyon
open Trellis Reef
open Real (exp log)


variable {a b c d h i j k l m n p r s t u v w B D E K L P Q R M N : ℕ}

/-- A bank of complete or partial product alphabets. The chosen code may
depend on the entire finite adversary book. The multiplicity guarantee
is deterministic across two independently chosen codes. -/
structure Frame (J : Type) (P d h : ℕ) where
  Code : Type
  patch : Code → J → Finset (ZMod P)
  area : J → ℕ
  fee : J → J → ℕ
  width : ℕ
  toll : ℝ
  size : ∀ v j, (patch v j).card = area j
  cap : ∀ v w j k, Bound (patch v j) (patch w k) (fee j k)
  post : ∀ {I : Type} [Fintype I] {B : ℕ} {q : ℝ} (β : Book I B q) (who : I → J),
    ∃ v, Shield β (patch v ∘ who) d h width (toll * baseCost q B h)

variable {I J : Type} [Fintype I] {q : ℝ}

def start (d h : ℕ) (X : J → Finset (ZMod P)) (hp : 0 < P)
    (C : J → J → ℕ) (hc : ∀ j k, Bound (X j) (X k) (C j k)) : Frame J P d h where
  Code := Unit
  patch := fun _ => X
  area := fun j => (X j).card
  fee := C
  width := 0
  toll := 1
  size := fun _ _ => rfl
  cap := fun _ _ => hc
  post := fun β who => ⟨(),by rw [one_mul]; exact initial β (X ∘ who) hp d h⟩

def blank (J : Type) (d h : ℕ) : Frame J 1 d h :=
  start d h (fun _ => {0}) (by decide) (fun _ _ => 1)
    (fun _ _ _ => card_le_one.mpr (fun _ _ _ _ => Subsingleton.elim _ _))

variable [NeZero P] [NeZero R]

def Frame.add (F : Frame J P d h) {D u : ℕ} (hw : Window D d h)
    (V : J → Finset (ZMod R)) (hu : d ≤ u) (hv : u ≤ h) (hl : 16^u ≤ R)
    (hs : ∀ j, (V j).card ≤ D*4^u)
    (C : J → J → ℕ) (hc : ∀ j k, Bound (V j) (V k) (C j k)) :
    Frame J (P*R) d h where
  Code := F.Code × (ZMod P → ZMod R)
  patch := fun z j => wheel (F.patch z.1 j) (V j) z.2
  area := fun j => F.area j * (V j).card
  fee := fun j k => F.fee j k * C j k
  width := F.width + u
  toll := bump D * F.toll
  size z j := by rw [wheel_size,F.size]
  cap v w j k := joins (F.cap v.1 w.1 j k) (hc j k) v.2 w.2
  post β who := by
    obtain ⟨v,hv'⟩ := F.post β who
    obtain ⟨w,hh⟩ := hv'.turn (F:=V ∘ who) hw hu hv hl (fun i => hs (who i))
    exact ⟨(v,w),by rw [mul_assoc];exact hh⟩

/-- An exceptional panel can have any size/cap and any prescribed turns.
Pay only its declared width in the attenuation budget. -/
def Frame.fix (F : Frame J P d h) {u : ℕ} (V : J → Finset (ZMod R))
    (hl : 16^u ≤ R) (w : ZMod P → ZMod R)
    (C : J → J → ℕ) (hc : ∀ j k, Bound (V j) (V k) (C j k)) :
    Frame J (P*R) d h where
  Code := F.Code
  patch := fun z j => wheel (F.patch z j) (V j) w
  area := fun j => F.area j * (V j).card
  fee := fun j k => F.fee j k * C j k
  width := F.width + u
  toll := 4^u * F.toll
  size z j := by rw [wheel_size,F.size]
  cap v v' j k := joins (F.cap v v' j k) (hc j k) w w
  post β who := by
    obtain ⟨v,hv⟩ := F.post β who
    exact ⟨v,by rw [mul_assoc];exact hv.ignore (F:=V ∘ who) hl w⟩

end Erdos749.Canyon
