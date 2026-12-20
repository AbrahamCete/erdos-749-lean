import Erdos749.HorizonFamily

open Finset Real Filter AdditiveCombinatorics Erdos749.Moment.Octa
open scoped Classical Topology
noncomputable section
namespace Erdos749.Moment.Horizon

open Mosaic Quint Localize Sextet
variable {X Y S T D P Q I U Z : V} {i j q m n k N R H L s t a₁ a₂ a₃ : ℕ}
  {a : Coin} {K δ σ c b : ℝ} {C G : Finset V}
  {B u r ε : ℝ}


abbrev Seed := ℕ × ℕ × ℕ
abbrev Draw := Tag × Seed
def draws (i q m : ℕ) (S : V) := tags i q S ×ˢ (range m ×ˢ range m ×ˢ range m)

def lo (q m : ℕ) (d : Draw) := d.1.2.1.1 + q*(4*m+d.2.1)
def mid (q m : ℕ) (d : Draw) := d.1.2.2.1 + q*(10*m+d.2.2.1)
def high (q m : ℕ) (d : Draw) := d.1.1 + q*(40*m+d.2.2.2)

def column (i q m : ℕ) (d : Draw) : V :=
  {lo q m d, mid q m d, i+high q m d-mid q m d, i+high q m d-lo q m d,
    high q m d-q, high q m d}

variable {d e : Draw}

lemma slots (hd : d ∈ draws i q m S) :
    d.2.1 < m ∧ d.2.2.1 < m ∧ d.2.2.2 < m := by
  simpa only [mem_product,mem_range] using (mem_product.mp hd).2

lemma bases (hd : d ∈ draws i q m S) :
    d.1.1 ∈ S ∧ (d.1.2.1.1 ∈ S ∧ d.1.2.1.2 ∈ S) ∧
    (d.1.2.2.1 ∈ S ∧ d.1.2.2.2 ∈ S) := by
  simpa only [mem_product] using (mem_filter.mp (mem_product.mp hd).1).1

lemma shape (hs : S ⊆ range q) (hi : i < q) (hd : d ∈ draws i q m S) :
    Frame i q (q*m) (column i q m d)
      (lo q m d) (mid q m d) (i+high q m d-mid q m d) (i+high q m d-lo q m d)
      (high q m d-q) (high q m d) := by
  obtain ⟨h1,h2,h3⟩ := slots hd
  obtain ⟨hw,⟨hx,_⟩,hy,_⟩ := bases hd
  have hp : q ≤ q*m := Nat.le_mul_of_pos_right _ (by omega)
  have he (z) (hz : z ∈ S) (x) (hx : x < m) : z + q*x < q*m := by
    have hh := Nat.mul_le_mul_left q (show x+1 ≤ m by omega)
    rw [mul_add,mul_one] at hh
    have := mem_range.mp (hs hz)
    omega
  have := he _ hx _ h1; have := he _ hy _ h2; have := he _ hw _ h3
  have h4 (k : ℕ) : q*(k*m) = k*(q*m) := by ring
  refine ⟨hi,hp,rfl,?_,?_,?_,?_,?_,?_⟩ <;>
    simp only [lo,mid,high,mul_add,h4] <;> omega

lemma used (hs : S ⊆ range q) (hi : i < q) (hd : d ∈ draws i q m S) :
    column i q m d ∈ family i q m := by
  have hh := shape hs hi hd
  exact mem_filter.mpr ⟨mem_powerset.mpr (fun _ hj => mem_range.mpr (hh.zone hj).2),
    _,_,_,_,_,_,hh⟩

lemma slots_eq (hs : S ⊆ range q) (hi : i < q) (hd : d ∈ draws i q m S) :
    lo q m d % q = d.1.2.1.1 ∧ mid q m d % q = d.1.2.2.1 ∧
      high q m d % q = d.1.1 ∧ (high q m d - q) % q = d.1.1 ∧
      (i+high q m d-lo q m d) % q = d.1.2.1.2 ∧
      (i+high q m d-mid q m d) % q = d.1.2.2.2 := by
  obtain ⟨hw,⟨hx,hu⟩,hy,hz⟩ := bases hd
  have hh := (shape hs hi hd).link
  have hl (b) (hb : b ∈ S) (t) : (b+q*t)%q = b := by
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (mem_range.mp (hs hb))]
  have h1 : lo q m d % q = d.1.2.1.1 := hl _ hx _
  have h2 : mid q m d % q = d.1.2.2.1 := hl _ hy _
  have h3 : high q m d % q = d.1.1 := hl _ hw _
  refine ⟨h1,h2,h3,?_,?_⟩
  · rw [← Nat.add_mod_right _ q,show high q m d-q+q=high q m d by omega,h3]
  have mate (x b c) (hb : b ∈ S) (hc : c ∈ S) (he : x%q=b)
      (ha : x+(i+high q m d-x)=i+high q m d)
      (hg : (b+c)%q=(i+d.1.1)%q) : (i+high q m d-x)%q=c := by
    have he' : x ≡ b [MOD q] := he.trans (Nat.mod_eq_of_lt (mem_range.mp (hs hb))).symm
    have hw' : high q m d ≡ d.1.1 [MOD q] :=
      h3.trans (Nat.mod_eq_of_lt (mem_range.mp (hs hw))).symm
    have hj : x+(i+high q m d-x) ≡ b+c [MOD q] := by
      rw [ha]
      exact ((Nat.ModEq.refl i).add hw').trans (Nat.ModEq.symm hg)
    exact Eq.trans (Nat.ModEq.add_left_cancel he' hj) (Nat.mod_eq_of_lt (mem_range.mp (hs hc)))
  have ht := (mem_filter.mp (mem_product.mp hd).1).2
  exact ⟨mate _ _ _ hx hu h1 hh.1 ht.1,mate _ _ _ hy hz h2 hh.2.1 ht.2⟩

lemma residues (hs : S ⊆ range q) (hi : i < q) (hd : d ∈ draws i q m S)
    (hj : j ∈ column i q m d) : j%q ∈ S := by
  obtain ⟨hw,⟨hx,hu⟩,hy,hz⟩ := bases hd
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := slots_eq hs hi hd
  simp only [column,mem_insert,mem_singleton] at hj
  rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [h1,h2,h3,h4,h5,h6] <;> assumption

lemma distinct (hs : S ⊆ range q) (hi : i < q) (m) :
    Set.InjOn (column i q m) (draws i q m S) := by
  intro d hd e he hh
  have ht := shape hs hi he
  rw [← hh] at ht
  obtain ⟨h1,h2,h3⟩ := (shape hs hi hd).recognize ht
  obtain ⟨u1,u2,u3,_,u5,u6⟩ := slots_eq hs hi hd
  obtain ⟨v1,v2,v3,_,v5,v6⟩ := slots_eq hs hi he
  rw [h1,v1] at u1
  rw [h2,v2] at u2
  rw [h3,v3] at u3
  rw [h1,h3,v5] at u5
  rw [h2,h3,v6] at u6
  have hp : 0 < q := by omega
  simp only [lo,mid,high,u1,u2,u3,add_right_inj,Nat.mul_right_inj hp.ne'] at h1 h2 h3
  exact Prod.ext (Prod.ext u3.symm (Prod.ext (Prod.ext u1.symm u5.symm)
    (Prod.ext u2.symm u6.symm))) (Prod.ext h1 (Prod.ext h2 h3))

end Erdos749.Moment.Horizon
