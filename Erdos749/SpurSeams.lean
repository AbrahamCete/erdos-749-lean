import Erdos749.SpurCrown
import Erdos749.LarchFixed

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Spur
open Packets Fault Basalt
open Scree (labels labels_spec labels_pos labels_le free_iff)

variable {a b c d e f g h i j k l m n p q r s t u v w x y z C D F₀ H J K L M N R T : ℕ}
  {F G S U V I J : Finset ℕ}
variable {A : Set ℕ}

open Fjord Larch

lemma residue_join (P : Finset (Trellis.Word a)) (G : Finset ℕ) (j : ℕ) :
    (residues (Fjord.join P G (fun _ => 0)) (a+j)).card ≤ P.card * (residues G j).card := by
  let f := fun z : Trellis.Word a × ℕ => Fjord.attach z.1 z.2 % 4^(a+j)
  rw [← card_product]
  refine le_trans (card_le_card ?_) (card_image_le (f:=f))
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨p,z⟩,hp,rfl⟩ := mem_image.mp hy
  obtain ⟨hp,hz⟩ := mem_product.mp hp
  refine mem_image.mpr ⟨(p,z%4^j),mem_product.mpr ⟨hp,mem_image_of_mem _ hz⟩,?_⟩
  simp only [f,Fjord.attach,add_zero,pow_add,← Nat.mul_mod_mul_left,Nat.add_mod_mod]

lemma residue_lift (G : Finset ℕ) (hl : j ≤ n) :
    (residues (lifted n G) j).card ≤ (residues G j).card := by
  apply card_le_card
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  obtain ⟨i,-,z,hz,rfl⟩ := mem_lifted.mp hy
  have hd : 4^j ∣ (i+1)*4^n := dvd_mul_of_dvd_right (Nat.pow_dvd_pow _ hl) _
  exact mem_image.mpr ⟨z,hz,by rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]⟩

lemma residue_zero (G : Finset ℕ) (hD : 1 ≤ D) : (residues G 0).card ≤ D*2^0 := by
  rw [pow_zero,mul_one]
  refine le_trans ?_ hD
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨a,-,rfl⟩ := mem_image.mp hx
  obtain ⟨b,-,rfl⟩ := mem_image.mp hy
  simp [Nat.mod_one]

def Seams (F : Calendar) (I : Set ℕ) (D : ℕ) :=
  ∀ n ∈ I, ∀ t ∈ I, t < n → ∃ j ≤ t, n-j ≤ 10001*(n-t) ∧
    (residues (F n) j).card ≤ D*2^j

theorem Seams.up {I S : Set ℕ} {o j : ℕ → ℕ} {G : Calendar}
    (hs : Split I S o j) (ht : ∀ n ∈ I, Fjord.toll (o n) (j (o n)) ≤ 10001)
    (hC : 1 ≤ C) (hD : 1 ≤ D) (Q : ∀ a, CardAt C a) (hg : Seams G S D) :
    Seams (rollup G o Q) I (C*D) := by
  intro n hn t ht' htn
  rcases hs.cut n hn t ht' htn.le with hl|he
  · have hb := ht n hn
    have hh : o n + 1 < 10001*(j (o n)+1) :=
      (Nat.div_lt_iff_lt_mul (by positivity)).mp hb
    have := hs.left n
    exact ⟨0,Nat.zero_le _,by omega,residue_zero _ (Nat.mul_pos hC hD)⟩
  have ha := hs.left t
  have hv := hs.inner t ht'
  rw [he] at hv ha
  obtain ⟨u,hu,hu',hv'⟩ := hg _ (hs.inner n hn) _ hv (by omega)
  refine ⟨o n + u,by omega,by omega,?_⟩
  unfold rollup
  split
  · rename_i h
    simpa [h] using hv'.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hC))
  refine (residue_join ..).trans ((Nat.mul_le_mul (Q (o n)).property.size hv').trans_eq ?_)
  rw [pow_add];ring

end Erdos749.Spur
