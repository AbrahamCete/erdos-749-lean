import Erdos749.CascadeNormalize

open Finset Real Filter AdditiveCombinatorics
open scoped Classical Topology
noncomputable section
namespace Erdos749.Cascade

/-! A finite certificate of rates, independent of any horizon or local
search. Index zero is the bottom clock. Index i+1 translates the
first i+1 clocks and then prefixes a fresh prime alphabet. -/

structure Tower where
  m : ℕ
  g : ℕ
  c : ℕ → Clock
  e : ℕ → ℕ
  b : ℕ → ℕ
  U : ℕ → ℕ

namespace Tower
variable (a : Tower)

def layer (i : ℕ) : Level := ⟨a.c (i+1),a.b i,a.e i⟩
def D := a.b a.m
def slack := 100*(a.m+1)
def toll (i : ℕ) := 27*i+3
def last (k l : ℕ) := Nat.findGreatest (fun j => (a.c j).Active k l) a.m
def fee (k l : ℕ) := a.U (a.last k l)*l+a.slack*k
def beginAt :=
  a.g+a.m+deadline (ambient a.D) a.D+((range (a.m+1)).sup fun i => (a.c i).start)
def state (N : ℕ) : State := ⟨a.beginAt,N,a.g,a.fee⟩

structure Valid : Prop where
  positive : 1 ≤ a.g
  diagonal : 2^a.m ≤ a.g
  tall : 1 ≤ a.e a.m
  size : ∀ i ≤ a.m, a.b i ≤ a.D
  base_e : (a.c 0).e = a.e 0+3
  base_b : (a.c 0).h = a.b 0
  many : ∀ i ≤ a.m, 6 ≤ (a.c i).e
  base_room : (a.c 0).e+13 ≤ a.D
  base_pay : (a.c 0).e*(2*(a.c 0).e+a.D+a.D)+((a.c 0).e+13)*(a.c 0).h+a.D ≤
    (a.c 0).e*((a.c 0).h+((a.c 0).e+13))+a.D*(a.c 0).h
  rate : ∀ i < a.m, (a.layer i).R = a.e (i+1)+3
  width : ∀ i < a.m, (a.layer i).H = a.b (i+1)
  weight : ∀ i < a.m, ∀ j, i < j → j ≤ a.m → (a.layer i).R ≤ a.U j * a.g
  pay : ∀ i < a.m, ∀ j, i < j → j ≤ a.m →
    (a.layer i).Rates a.D (a.U j) (a.c j) (2*a.slack)

variable {a} {i N k l : ℕ}

lemma first (hi : i ≤ a.m) : (a.c i).start ≤ (a.state N).L := by
  apply le_trans (b := (range (a.m+1)).sup (fun j => (a.c j).start))
  · exact le_sup (f := fun j => (a.c j).start) (mem_range.mpr (by omega))
  · exact Nat.le_add_left _ _

lemma period : a.g ≤ (a.state N).L ∧ a.m ≤ (a.state N).L ∧
    deadline (ambient a.D) a.D ≤ (a.state N).L := by
  unfold state beginAt
  simp only
  omega

lemma maximal (hi : i < a.m) (ha : (a.layer i).c.Active k l) :
    i < a.last k l ∧ a.last k l ≤ a.m ∧ (a.c (a.last k l)).Active k l := by
  have hh : (a.c (i+1)).Active k l := ha
  exact ⟨Nat.le_findGreatest (Nat.succ_le_iff.mpr hi) hh,
    Nat.findGreatest_le _,Nat.findGreatest_spec (P := fun j => (a.c j).Active k l) (Nat.succ_le_iff.mpr hi) hh⟩

lemma Valid.balanced (ha : a.Valid) (hi : i < a.m)
    (hx : (a.layer i).c.Active k l) :
    Balance (a.state N) (a.layer i).R 0 (toll i) k l := by
  obtain ⟨h₁,h₂,_⟩ := maximal hi hx
  have hu := ha.weight i hi _ h₁ h₂
  have hs : toll i+0+12 ≤ a.slack*a.g := by
    refine le_trans ?_ (Nat.le_mul_of_pos_right _ ha.positive)
    unfold toll slack
    omega
  change (a.layer i).R*l + (toll i+0+12)*k ≤ (a.U (a.last k l)*l+a.slack*k)*a.g
  linarith only [Nat.mul_le_mul_right l hu,Nat.mul_le_mul_right k hs]

lemma Valid.payment (ha : a.Valid) (hi : i < a.m)
    (hkl : Mixed (a.state N) k l) (hx : (a.layer i).c.Active k l) :
    (a.layer i).Pay a.D (toll i) (a.state N) k l := by
  obtain ⟨h₁,h₂,h₃⟩ := maximal hi hx
  have hl := ha.positive.trans ((period (a := a) (N := N)).1.trans hkl.1)
  apply (a.layer i).pay_with _ hl hkl.2.1 h₃ _ (ha.pay i hi _ h₁ h₂)
  change a.U (a.last k l)*l+a.slack*k+3*k+toll i*k+k ≤ _
  have hs : 4+toll i ≤ a.slack := by unfold toll slack; omega
  linarith only [Nat.mul_le_mul_right k hs]

end Tower

end Erdos749.Cascade
