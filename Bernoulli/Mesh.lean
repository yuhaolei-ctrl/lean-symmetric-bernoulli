module

public import Bernoulli.ColumnRule
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Approximating a real square matrix by integer grids

Only the existence of one sufficiently fine mesh will be needed.
-/

@[expose] public section

namespace Bernoulli.Parity

open Matrix Filter Topology

variable {D : Type}

noncomputable def mesh (A : Matrix D D ℝ) (q : ℕ) : Matrix D D ℤ :=
  Matrix.of fun i j => ⌊A i j * (q:ℝ)⌋

noncomputable def rescale (M : Matrix D D ℤ) (q : ℕ) : Matrix D D ℝ :=
  (q:ℝ)⁻¹ • M.map (Int.castRingHom ℝ)

theorem floor_ratio (a : ℝ) :
    Tendsto (fun x : ℝ => (⌊a*x⌋:ℝ)/x) atTop (𝓝 a) := by
  have ha : Tendsto (fun x : ℝ => a - x⁻¹) atTop (𝓝 (a-0)) :=
    tendsto_const_nhds.sub tendsto_inv_atTop_zero
  rw [sub_zero] at ha
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [le_div_iff₀ hx,sub_mul,inv_mul_cancel₀ hx.ne']
    linarith only [Int.lt_floor_add_one (a*x)]
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  exact (div_le_iff₀ hx).mpr (Int.floor_le _)

theorem mesh_limit (A : Matrix D D ℝ) :
    Tendsto (fun q : ℕ => rescale (mesh A q) q) atTop (𝓝 A) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  have hh := (floor_ratio (A i j)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  simpa only [Function.comp_def,rescale,mesh,Matrix.smul_apply,smul_eq_mul,
    Matrix.map_apply,Matrix.of_apply,Int.coe_castRingHom,div_eq_inv_mul] using hh

variable [Fintype D] [DecidableEq D]

theorem grid_mesh {A : Matrix D D ℝ} (ha : A.det ≠ 0) {ε : ℝ} (hp : 0 < ε) :
    ∃ (q : ℕ) (M : Matrix D D ℤ), 0 < q ∧
      (rescale M q).det ≠ 0 ∧ |(rescale M q).det| ≤ 2 * |A.det| ∧
      ∀ i j, |(A * (rescale M q)⁻¹ - 1) i j| ≤ ε := by
  let B := fun q => rescale (mesh A q) q
  have hb : Tendsto B atTop (𝓝 A) := mesh_limit A
  have hd : Tendsto (fun q => (B q).det) atTop (𝓝 A.det) :=
    continuous_id.matrix_det.continuousAt.tendsto.comp hb
  have hc : ContinuousAt Inv.inv A := continuousAt_matrix_inv A (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ ha)
  have he : Tendsto (fun q => A * (B q)⁻¹ - 1) atTop (𝓝 0) := by
    have hh : Tendsto (fun q => A * (B q)⁻¹ - 1) atTop (𝓝 (A * A⁻¹ - 1)) :=
      (tendsto_const_nhds.mul (hc.tendsto.comp hb)).sub tendsto_const_nhds
    rwa [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ha),sub_self] at hh
  have hl : ∀ᶠ q in atTop, ∀ i j, |(A * (B q)⁻¹ - 1) i j| ≤ ε := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hh := (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp he i) j).abs
    exact (hh.eventually (gt_mem_nhds (by simpa using hp : |(0 : Matrix D D ℝ) i j| < ε))).mono
      fun _ h => h.le
  have ht := hd.abs.eventually (gt_mem_nhds (show |A.det| < 2*|A.det| by
    linarith only [abs_pos.mpr ha]))
  obtain ⟨q,hq,hq',hs,hh⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((hd.eventually_ne ha).and (ht.and hl))).exists
  exact ⟨q,mesh A q,hq,hq',hs.le,hh⟩

end Bernoulli.Parity
