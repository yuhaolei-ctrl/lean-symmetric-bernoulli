module

public import Bernoulli.BlockTail

/-!
# Corank can only increase on reducing an integral matrix modulo a prime

Lift the two changes of basis putting the reduced matrix in rank normal
form. Their product with the integer matrix has a minor that is the
identity modulo q. This also gives a nonvanishing real minor.
-/

@[expose] public section

namespace Bernoulli

open Matrix Sum Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q : ℕ} [Fact q.Prime]

theorem lift_mod (M : Matrix ι ι (ZMod q)) :
    ∃ L : Matrix ι ι ℤ, (Int.castRingHom (ZMod q)).mapMatrix L = M := by
  refine ⟨of fun i j => ((M i j).val : ℤ),?_⟩
  ext i j
  simp

theorem real_det_of_mod {M : Matrix ι ι ℤ}
    (h : ((Int.castRingHom (ZMod q)).mapMatrix M).det ≠ 0) :
    ((Int.castRingHom ℝ).mapMatrix M).det ≠ 0 := by
  rw [← RingHom.map_det] at h ⊢
  have hn : M.det ≠ 0 := by intro he; exact h (by rw [he,map_zero])
  exact Int.cast_ne_zero.mpr hn

theorem rank_mod_le (q : ℕ) [Fact q.Prime] (M : Matrix ι ι ℤ) :
    ((Int.castRingHom (ZMod q)).mapMatrix M).rank ≤ ((Int.castRingHom ℝ).mapMatrix M).rank := by
  let f := Int.castRingHom (ZMod q)
  let g := Int.castRingHom ℝ
  let A := f.mapMatrix M
  obtain ⟨V,U,e,_,_,he⟩ := exists_rank_normal_form A
  obtain ⟨L,hL⟩ := lift_mod V
  obtain ⟨R,hR⟩ := lift_mod U
  let i : Fin A.rank → ι := fun j => e.symm (inl j)
  let C := (L*M*R).submatrix i i
  have hc : f.mapMatrix C = 1 := by
    change (f.mapMatrix (L*M*R)).submatrix i i = _
    rw [map_mul,map_mul,show f.mapMatrix L = V from hL,show f.mapMatrix R = U from hR]
    change (V*A*U).submatrix i i = _
    rw [he]
    ext j k
    simp [i]
  have hr : (g.mapMatrix C).rank = A.rank := by
    have hd : (f.mapMatrix C).det ≠ 0 := by rw [hc,det_one]; exact one_ne_zero
    exact (rank_of_det_ne_zero (real_det_of_mod hd)).trans (Fintype.card_fin _)
  change A.rank ≤ (g.mapMatrix M).rank
  rw [← hr]
  change ((g.mapMatrix (L*M*R)).submatrix i i).rank ≤ _
  rw [map_mul,map_mul]
  exact ((rank_submatrix_le _ _ _).trans (rank_mul_le_left _ _)).trans (rank_mul_le_right _ _)

theorem defect_mod_ge (q : ℕ) [Fact q.Prime] (M : Matrix ι ι ℤ) :
    defect ((Int.castRingHom ℝ).mapMatrix M) ≤
      defect ((Int.castRingHom (ZMod q)).mapMatrix M) := by
  have h := rank_mod_le q M
  have h1 := rank_defect ((Int.castRingHom ℝ).mapMatrix M)
  have h2 := rank_defect ((Int.castRingHom (ZMod q)).mapMatrix M)
  omega

theorem real_block_large {k : ℕ} (hmin : 100000 ≤ k) (hmax : k ≤ 2*Fintype.card ι)
    (T : Matrix (ι ⊕ ι) (ι ⊕ ι) ℤ) :
    prob (fun A => k ≤ defect (bits A + (Int.castRingHom ℝ).mapMatrix T)) ≤
      (1/2:ℝ)^(4*Fintype.card ι*(k/100000)) := by
  obtain ⟨p,hp,h,_⟩ := field_exists (block_parameters hmin hmax).1
  have : Fact p.Prime := ⟨hp⟩
  refine le_trans ?_ (mod_block_large h hmin hmax ((Int.castRingHom (ZMod p)).mapMatrix T))
  apply prob_mono
  intro A ha
  have hl := defect_mod_ge p (intBits A + T)
  rw [map_add,map_add,cast_bits,cast_binary] at hl
  exact ha.trans hl

end Bernoulli
