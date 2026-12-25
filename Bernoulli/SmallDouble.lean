module

public import Bernoulli.Deep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Growth of difference sets in finite abelian groups

Below a doubling factor of three halves the difference set is closed
under subtraction. This also works at composite moduli.
-/

@[expose] public section

namespace Bernoulli

open Finset
open scoped Pointwise

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def shifts (S : Finset G) (d : G) : Finset G := S.filter fun x => x - d ∈ S

@[simp] theorem mem_shifts {S : Finset G} {x d : G} :
    x ∈ shifts S d ↔ x ∈ S ∧ x - d ∈ S := mem_filter

theorem many_shifts {S : Finset G} (h : 2 * #(S-S) < 3 * #S) {d : G}
    (hd : d ∈ S-S) : #S < 2 * #(shifts S d) := by
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hd
  let A := S.image (fun x => x - a)
  let B := S.image (fun x => x - b)
  have ha' : #A = #S := card_image_of_injective _ (fun _ _ he => sub_left_inj.mp he)
  have hb' : #B = #S := card_image_of_injective _ (fun _ _ he => sub_left_inj.mp he)
  have hs : A ∪ B ⊆ S-S := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact sub_mem_sub hy ha
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
      exact sub_mem_sub hy hb
  have hi : #(A ∩ B) ≤ #(shifts S (a-b)) := by
    apply card_le_card_of_injOn (fun x => x+a)
    · intro x hx
      obtain ⟨ha',hb'⟩ := mem_inter.mp hx
      obtain ⟨y,hy,hxy⟩ := mem_image.mp ha'
      obtain ⟨z,hz,hxz⟩ := mem_image.mp hb'
      change x+a ∈ shifts S (a-b)
      rw [mem_shifts,show x+a-(a-b) = x+b by abel]
      exact ⟨by rwa [← hxy,sub_add_cancel],by rwa [← hxz,sub_add_cancel]⟩
    · exact fun _ _ _ _ he => add_right_cancel he
  have := card_union_add_card_inter A B
  have := card_le_card hs
  omega

/-- The difference set is a subgroup when doubling is sufficiently small. -/
theorem sub_closed {S : Finset G} (h : 2 * #(S-S) < 3 * #S) {d e : G}
    (hd : d ∈ S-S) (he : e ∈ S-S) : d-e ∈ S-S := by
  have hu : shifts S d ∪ shifts S e ⊆ S :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hi : (shifts S d ∩ shifts S e).Nonempty := by
    apply card_pos.mp
    have := many_shifts h hd
    have := many_shifts h he
    have := card_le_card hu
    have := card_union_add_card_inter (shifts S d) (shifts S e)
    omega
  obtain ⟨x,hx⟩ := hi
  obtain ⟨hd',he'⟩ := mem_inter.mp hx
  exact mem_sub.mpr ⟨x-e,(mem_shifts.mp he').2,x-d,(mem_shifts.mp hd').2,by abel⟩

omit [DecidableEq G] in
theorem contains_multiples {S : Finset G} (hc : ∀ x ∈ S, ∀ y ∈ S, x-y ∈ S)
    {z : G} (hz : z ∈ S) (n : ℕ) : n • z ∈ S := by
  have h0 : (0:G) ∈ S := sub_self z ▸ hc z hz z hz
  have hn : -z ∈ S := zero_sub z ▸ hc 0 h0 z hz
  induction n with
  | zero => simpa using h0
  | succ n ih => simpa [succ_nsmul] using hc _ ih _ hn

/-- Every subtraction-closed set containing these elements is the whole group. -/
def Fills (S : Finset G) : Prop :=
  ∀ D : Finset G, S ⊆ D → (∀ x ∈ D, ∀ y ∈ D, x-y ∈ D) → ∀ x, x ∈ D

omit [DecidableEq G] in
theorem Fills.mono {S T : Finset G} (h : Fills S) (he : S ⊆ T) : Fills T :=
  fun D hd => h D (he.trans hd)

theorem fills_unit {q : ℕ} [NeZero q] {S : Finset (ZMod q)} {z : ZMod q}
    (hz : z ∈ S) (hu : IsUnit z) : Fills S := by
  intro D hd hc x
  have h := contains_multiples hc (hd hz) (x * z⁻¹).val
  rwa [nsmul_eq_mul,ZMod.natCast_zmod_val,mul_assoc,ZMod.inv_mul_of_unit z hu,mul_one] at h

theorem subset_sub_self {S : Finset G} (hz : (0:G) ∈ S) : S ⊆ S-S :=
  fun _ hx => mem_sub.mpr ⟨_,hx,0,hz,sub_zero _⟩

end Bernoulli
