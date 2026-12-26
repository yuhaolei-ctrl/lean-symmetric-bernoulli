module

public import Bernoulli.ReverseTrips
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting a whole fiber by the number of marked maximal extensions
-/

@[expose] public section

namespace Bernoulli.Plane

open Finset

open Bernoulli.Frame Bernoulli.Reverse Bernoulli.Exchange Matrix Sum Parity Real
variable {n l u v t i j p : ℕ} {K S T : ℝ} {a b c d e : ℤ} {f g : Bool}
set_option exponentiation.threshold 3000
variable {X Y : Scene n} {P Q R E G W : Point n} {F V : Finset (Point n)}
variable {x y z : Col n} {D : Sample (Fin n)} {C : Form n} {L : Set (Vec n)}
variable {A : Sample (Idx n)} {H : Columns n}
variable {Z W' : Vec n} {i' j' : Idx n}
variable {U V' : MapR n}
variable {γ : Gauge X} {α β ε δ : ℝ} {M : ℕ}
variable {ζ : ℤ × ℤ}
variable {b₀ : Bool}
variable {r s : Trip n} {B : Label} {w : Base (Fin n)} {Zs : Finset (Trip n)}

theorem trips_at (hk : Budget n K) (hw : Window n l u)
    (hh : ∀ r ∈ Zs, Travels r H l u v K M p) (hc : ∀ r ∈ Zs, r.info = B)
    (hd : ∀ r ∈ Zs, r.data = w) (hfin : Exchange.Outside H w →
      Finite {L // Complete (readTable B w) L}) :
    (#Zs:ℝ) ≤ visits l M * (ind (Exchange.Outside H w) * mass p (readTable B w)) := by
  classical
  by_cases h : Zs.Nonempty
  · obtain ⟨r₀,h₀⟩ := h
    have he := (hh _ h₀).accepted.2
    rw [hd _ h₀] at he
    rw [ind_of_true he,one_mul]
    have hf := finite_eligible (hfin he) p
    let f (r : Trip n) := r.target.L
    let V := Zs.image f
    have hV : #V ≤ Nat.card {L // Exchange.Eligible p (readTable B w) L} := by
      have hm : ∀ L ∈ V, Exchange.Eligible p (readTable B w) L := by
        intro L hL
        obtain ⟨r,hr,rfl⟩ := mem_image.mp hL
        have ht := (hh _ hr).eligible
        rw [hc _ hr,hd _ hr] at ht
        exact ht
      let g : V → {L // Exchange.Eligible p (readTable B w) L} :=
        fun L => ⟨L.val,hm L.val L.property⟩
      have hi : Function.Injective g := fun _ _ h => Subtype.ext (congrArg
        (fun L : {L // Exchange.Eligible p (readTable B w) L} => L.val) h)
      simpa only [Nat.card_eq_fintype_card (α := V),Fintype.card_coe] using
        Nat.card_le_card_of_injective _ hi
    have h1 (L) (_ : L ∈ V) : #{r ∈ Zs | f r = L} ≤ visits l M :=
      reverse_trips hk hw (fun _ hr => hh _ (mem_filter.mp hr).1)
        (fun _ hr => hc _ (mem_filter.mp hr).1) (fun _ hr => hd _ (mem_filter.mp hr).1)
        (L := L) (fun _ hr => (mem_filter.mp hr).2)
    have hu : Set.MapsTo f Zs V := fun _ hr => mem_image_of_mem f hr
    have hb : #Zs ≤ visits l M * #V := by
      rw [card_eq_sum_card_fiberwise hu]
      simpa [mul_comm] using sum_le_sum h1
    unfold mass
    exact_mod_cast hb.trans (Nat.mul_le_mul_left _ hV)
  rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero]
  exact mul_nonneg (by positivity) (mul_nonneg (ind_nonneg _) (mass_nonneg _ _))

theorem data_smaller (n : ℕ) : (Nat.card (Base (Fin n)):ℝ) ≤ Nat.card (Sample (Idx n)) := by
  rw [← Nat.card_congr (Exchange.joinBits (Fin n)),
    Nat.card_prod Corners (Base (Fin n))]
  exact Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ Nat.card_pos)

theorem label_width (hk : Budget n K) (hb : B ∈ codes n K) :
    |B.2.2| ≤ (Reverse.radius n:ℤ) := by
  have hh := mem_box.mp (mem_product.mp (mem_product.mp hb).2).2
  have hw : (width n K:ℝ) ≤ 2*K^2*n := Nat.floor_le (by positivity)
  exact hh.trans (by exact_mod_cast hw.trans hk.width)

end Bernoulli.Plane
