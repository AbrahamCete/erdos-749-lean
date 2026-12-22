import Erdos749.NarrowsRange

open Finset Filter Real AdditiveCombinatorics
open scoped Classical Topology BigOperators Pointwise
noncomputable section
namespace Erdos749.Narrows
open Trellis Harbor Splice
open Timber (epoch epoch_high epoch_le epoch_gt epoch_lower epoch_mono eventually_poly
  eventually_step tiny_epoch div_high bits bits_high bits_mono purse purse_pos purse_one
  purse_mono purse_high purse_dominates)
open Shoal (run run_eq run_pos run_dvd Start step spaced spaced' start_exists tone)
variable {a b c d e f g i j k l m n p q r s t u v w x y z C H K L M N Q R T : ℕ}

variable {τ σ : Tuning n}

lemma attend_join (hn : Mature n) (ha : a ≤ c) (hb : c ≤ b) (hc : Aligned n c) (hd : Aligned n b)
    {X : Word (c-a)} {Y : Word (b-c)} (hx : Attend τ a c X) (hy : Attend τ c b Y) :
    Attend τ a b (Splice.join (b-a) X Y) := by
  intro i hi hl hu
  have he : c-a+(b-c)=b-a := by omega
  rcases lt_or_ge i c with ht|ht
  · have := grid_stop hn (mem_sites.mp hi).2 hc ht
    rw [low_digit he (by omega)]
    exact hx _ hi hl ht
  have := grid_stop hn (mem_sites.mp hi).2 hd hu
  rw [high_digit he (by omega) (by omega),show i-a-(c-a)=i-c by omega]
  exact hy _ hi ht hu

lemma attend_step (hn : Mature n) (hs : Segment n a b) (ht : a < b)
    {X : Word (grain n a)} {Y : Word (b-(a+grain n a))}
    (hx : cleanDigit n a (τ a) X) (hy : Attend τ (a+grain n a) b Y) :
    Attend τ a b (Splice.join (b-a) X Y) := by
  intro i hi hl hu
  have := hs.right hn ht
  have he : grain n a+(b-(a+grain n a))=b-a := by omega
  rcases hl.eq_or_lt with he'|he'
  · subst i
    rw [Nat.sub_self,low_digit he (by omega),at_origin]
    exact hx
  have hh := grid_stop hn hs.first (mem_sites.mp hi).2 he'
  have := grid_stop hn (mem_sites.mp hi).2 hs.last hu
  rw [high_digit he (by omega) (by omega),show i-a-grain n a=i-(a+grain n a) by omega]
  exact hy _ hi hh hu

lemma at_site (hn : Mature n) (i : ℕ) (d f : Turn (grain n i)) (z : Word (grain n i)) :
    ∃ x y, cleanDigit n i d x ∧ cleanDigit n i f y ∧ x+y=z := by
  obtain ⟨U,hu,V,hv,x,hx,y,hy,he⟩ := guide_basis hn i (z-jump d-jump f)
  refine ⟨x+jump d,y+jump f,⟨U,hu,mem_image_of_mem _ hx⟩,
    ⟨V,hv,mem_image_of_mem _ hy⟩,?_⟩
  rw [add_add_add_comm,he]
  abel

lemma join_sum {X Y : Word u} {U V : Word v} {Z : Word m} (h : u+v=m)
    (hx : X+Y=bot u Z) (hy : U+V=top u v Z - pass X Y) :
    Splice.join m X U + Splice.join m Y V = Z := by
  apply word_ext h
  · rw [bot_sum (by omega),bot_join h,bot_join h,hx]
  rw [top_sum h.le,top_join h,top_join h,bot_join h,bot_join h,hy,sub_add_cancel]

lemma attend_cover {a : ℕ} (hn : Mature n) (τ σ : Tuning n) (hs : Segment n a b) (z : Word (b-a)) :
    ∃ x y, Attend τ a b x ∧ Attend σ a b y ∧ x+y=z := by
  rcases hs.le.eq_or_lt with ht|ht
  · exact ⟨z,0,fun _ _ h g => False.elim (by omega),
      fun _ _ h g => False.elim (by omega),add_zero _⟩
  obtain ⟨x,y,hx,hy,he⟩ := at_site hn a (τ a) (σ a) (bot (grain n a) z)
  have := grain_pos n a
  have := hs.right hn ht
  obtain ⟨X,Y,hX,hY,hXY⟩ := attend_cover hn τ σ (hs.tail hn ht)
    (top (grain n a) (b-(a+grain n a)) z - pass x y)
  exact ⟨_,_,attend_step hn hs ht hx hX,attend_step hn hs ht hy hY,
    join_sum (by omega) he hXY⟩
termination_by b-a
decreasing_by omega

end Erdos749.Narrows
