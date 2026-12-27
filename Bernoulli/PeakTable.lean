module

public import Bernoulli.SharpLink
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Existence of a positive maximum over pairs of regular positions
-/

@[expose] public section

namespace Bernoulli.Pole

open Finset

open Matrix Sum Real Transfer Gap
variable {n m l : ℕ} {I : Type} [Fintype I] [DecidableEq I]
variable {a b c h d t q s K C L R α β γ δ ε ρ τ μ : ℝ}
set_option exponentiation.threshold 3000
variable {A : Sample (Pos n)} {u v w x y z : Full n} {i j k r f g : Pos n}
variable {S T U V W : Finset (Pos n)}
variable {E : Sample (Fin (n+2)) → Prop}
open scoped Classical
variable {H : Family A u K τ} {ht : Table A u K R}
set_option maxHeartbeats 500000

theorem max_pair {J : Type} {T : Finset J} (F : J → J → ℝ) (hs : 0 < (#T:ℝ)) :
    ∃ i ∈ T, ∃ j ∈ T, ∀ x ∈ T, ∀ y ∈ T, F x y ≤ F i j := by
  have hn : T.Nonempty := pick_mem hs
  obtain ⟨⟨i,j⟩,hij,hh⟩ := exists_max_image (T ×ˢ T) (fun p => F p.1 p.2) (hn.product hn)
  obtain ⟨hi,hj⟩ := mem_product.mp hij
  exact ⟨i,hi,j,hj,fun x hx y hy => hh (x,y) (mem_product.mpr ⟨hx,hy⟩)⟩

theorem Family.edge_nonzero (H : Family A u K τ) :
    ∃ i ∈ pool K u, ∃ j ∈ pool K u, edge A u i j ≠ 0 := by
  by_contra! he
  obtain ⟨k,hk,i,hi,hki⟩ := pick_distinct (by linarith only [H.room] :
    1 < (#(pool K u):ℝ))
  have hk' := in_pool.mp hk
  have hi' := in_pool.mp hi
  obtain ⟨j,hj,h⟩ := (H.sharp_many hk' hi' hki (Subset.refl _)).pick
    (by linarith only [H.dense,H.range.budget])
  have hp := H.range.pos
  have hq := H.edge_eq (hk'.ne hp) (hi'.ne hp) ((in_pool.mp hj).ne hp)
  rw [he i hi j hj,he k hk i hi,he k hk j hj] at hq
  exact (abs_pos.mp (h.pos H hk' hi' hki)) (by linarith only [hq])

structure Peak (A : Sample (Pos n)) (u : Full n) (K R : ℝ) : Prop extends Table A u K R where
  attained : ∃ i j, Regular K u i ∧ Regular K u j ∧ |edge A u i j| = R

theorem Family.peak (H : Family A u K τ) : ∃ R, Peak A u K R := by
  obtain ⟨i,hi,j,hj,hmax⟩ := max_pair (fun i j => |edge A u i j|)
    (by linarith only [H.room] : 0 < (#(pool K u):ℝ))
  obtain ⟨a,ha,b,hb,he⟩ := H.edge_nonzero
  exact ⟨_,⟨⟨(abs_pos.mpr he).trans_le (hmax a ha b hb),
    fun x y hx hy => hmax x (in_pool.mpr hx) y (in_pool.mpr hy)⟩,
    i,j,in_pool.mp hi,in_pool.mp hj,rfl⟩⟩

theorem link_point (hK : 0 < K) (hj : Regular K u j) (A : Sample (Pos n)) (k i : Pos n) :
    |link A u k i j| ≤ K * sizeR n * rms (col A u k i) := by
  apply (link_le_col hK hj A k i).trans
  exact (mul_le_mul_of_nonneg_left (rms_point _ _) hK.le).trans_eq (by ring)

theorem Data.edge_size (H : Data A u) (hk : u k ≠ 0) (hi : u i ≠ 0) (hj : u j ≠ 0) :
    |edge A u i j| ≤ |edge A u k i| + |edge A u k j| + 2 * |link A u k i j| := by
  rw [H.edge_eq hk hi hj]
  refine (abs_sub _ _).trans (add_le_add (abs_add_le _ _) ?_)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]

end Bernoulli.Pole
