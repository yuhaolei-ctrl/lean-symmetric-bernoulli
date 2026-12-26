module

public import Bernoulli.ExchangeTrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# An explicit reverse multiplicity bound for each fixed destination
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

theorem Travels.recover (hr : Travels r H l u v K M p) (hs : Travels s H l u v K M p)
    (ht : r.target = s.target) (he : r.lead = s.lead) (hg : r.trail = s.trail) : r = s := by
  have hm := hs.moved
  rw [← ht] at hm
  obtain ⟨ha,hl,hp,hq⟩ := recovery hr.moved hm he hg
  have hc : r.src = s.src := by rw [Trip.src,Trip.src,ha,hl]
  have hu := hs.points
  rw [← hc] at hu
  exact Trip.ext ha hl (hr.points.1.ext hu.1 hp) (hr.points.2.ext hu.2 hq)

theorem fixed_dest (hr : r.info = B) (hd : r.data = w) (hl : r.target.L = L) :
    r.target = destination B w L := by
  exact r.target_eq.trans (by rw [hr,hd,hl])

def visits (l M : ℕ) := ((420*l+3)^2 * M)^2

theorem reverse_trips (hk : Budget n K) (hw : Window n l u)
    (hh : ∀ r ∈ Zs, Travels r H l u v K M p) (hc : ∀ r ∈ Zs, r.info = B)
    (hd : ∀ r ∈ Zs, r.data = w) (hl : ∀ r ∈ Zs, r.target.L = L) :
    #Zs ≤ visits l M := by
  classical
  by_cases h : Zs.Nonempty
  · obtain ⟨r₀,h₀⟩ := h
    let X := destination B w L
    let E := west w.2.1 B.1
    have ht : Regular X E (east w.2.2 B.2.1) := by
      have ht : Regular r₀.target (west r₀.data.2.1 r₀.info.1) (east r₀.data.2.2 r₀.info.2.1) :=
        (hh _ h₀).regular
      rw [fixed_dest (hc _ h₀) (hd _ h₀) (hl _ h₀),hd _ h₀,hc _ h₀] at ht
      exact ht
    obtain ⟨γ⟩ := ht.gauge
    have hp (r) (hr : r ∈ Zs) :
        Possible X K E M r.lead ∧ Possible X K E M r.trail := by
      have hh' : Possible r.target K (west r.data.2.1 r.info.1) M r.lead ∧
          Possible r.target K (west r.data.2.1 r.info.1) M r.trail := (hh _ hr).possible
      rw [fixed_dest (hc _ hr) (hd _ hr) (hl _ hr),hd _ hr,hc _ hr] at hh'
      exact hh'
    have hi : #Zs ≤ #((Zs.image Trip.lead) ×ˢ (Zs.image Trip.trail)) := by
      apply card_le_card_of_injOn (fun r => (r.lead,r.trail))
      · exact fun r hr => mem_product.mpr ⟨mem_image_of_mem _ hr,mem_image_of_mem _ hr⟩
      intro r hr s hs he
      exact (hh _ hr).recover (hh _ hs)
        ((fixed_dest (hc _ hr) (hd _ hr) (hl _ hr)).trans
          (fixed_dest (hc _ hs) (hd _ hs) (hl _ hs)).symm)
        (congrArg Prod.fst he) (congrArg Prod.snd he)
    rw [card_product] at hi
    rw [visits,sq (_ * M)]
    refine hi.trans (Nat.mul_le_mul (possible_bound (W := E) ht.sound hk hw γ ?_)
      (possible_bound (W := E) ht.sound hk hw γ ?_))
    · intro P hP
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hP
      exact (hp r hr).1
    intro P hP
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hP
    exact (hp r hr).2
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]
  omega

end Bernoulli.Plane
