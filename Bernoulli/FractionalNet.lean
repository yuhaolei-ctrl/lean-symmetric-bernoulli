module

public import Bernoulli.RowTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A fine integer mesh in the Euclidean unit ball
-/

@[expose] public section

namespace Bernoulli.Gap

open Finset

open Matrix Real Bulk
variable {I J : Type} [Fintype I]
variable {x y z : I → ℝ} {s : I → Bool} {T U V : Finset I} {i j : I}
variable {a b c d e h r t p q δ ε η α β ρ : ℝ} {k l m n : ℕ}
open Arc Parity
variable {M : ℕ}

theorem fraction_index (hm : 0 < M) (a : ℝ) :
    ∃ j : Fin M, (j.val:ℤ) = ⌊M*(a-(⌊a⌋:ℝ))⌋ := by
  let y := (M:ℝ)*(a-(⌊a⌋:ℝ))
  have hy : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (Int.floor_le a))
  have hb : y < M := mul_lt_of_lt_one_right (by positivity)
    (by linarith only [Int.lt_floor_add_one a])
  have h1 : 0 ≤ ⌊y⌋ := Int.floor_nonneg.mpr hy
  have h2 : ⌊y⌋ < (M:ℤ) := Int.floor_lt.mpr (by simpa using hb)
  exact ⟨⟨⌊y⌋.toNat,by omega⟩,Int.toNat_of_nonneg h1⟩

noncomputable def refineVec (u : I → ℤ) (j : I → Fin M) : I → ℝ :=
  (M:ℝ) • realVec u + (fun i => ((j i).val:ℝ))

noncomputable def mesh (I : Type) [Fintype I] (M : ℕ) : Finset (I → ℝ) := by
  classical
  exact ((net I) ×ˢ (univ : Finset (I → Fin M))).image (fun p => refineVec p.1 p.2)

theorem mesh_card (I : Type) [Fintype I] (M : ℕ) :
    #(mesh I M) ≤ (4096*M)^Fintype.card I := by
  classical
  rw [mesh,mul_pow]
  refine card_image_le.trans ?_
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin]
  exact Nat.mul_le_mul_right _ net_card

theorem mesh_exists (hm : 0 < M) (hx : energy x ≤ Fintype.card I) :
    ∃ y ∈ mesh I M, energy ((M:ℝ) • x - y) ≤ Fintype.card I := by
  classical
  let u := floorVec x
  have hu : u ∈ net I := by
    rw [in_net,Arc.Small]
    linarith only [floor_bound x,hx,Nat.cast_nonneg (α := ℝ) (Fintype.card I)]
  let z := (M:ℝ) • (x - realVec u)
  obtain ⟨j,hj⟩ := Classical.axiomOfChoice (fun i => fraction_index hm (x i))
  refine ⟨refineVec u j,mem_image.mpr ⟨(u,j),mem_product.mpr ⟨hu,mem_univ _⟩,rfl⟩,?_⟩
  have he : (M:ℝ) • x - refineVec u j = z - realVec (floorVec z) := by
    have h0 : (fun i => ((j i).val:ℝ)) = realVec (floorVec z) := by
      ext i
      change ((j i).val:ℝ) = (⌊M*(x i-(⌊x i⌋:ℝ))⌋:ℤ)
      exact_mod_cast hj i
    rw [refineVec,h0,← sub_sub,← smul_sub]
  rw [he]
  exact floor_error z

end Bernoulli.Gap
