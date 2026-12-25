module

public import Bernoulli.PrincipalBits

/-!
# Rank estimates for integral compressions

Any corank tail estimate uniform over symmetric shifts in a prime field
holds for the real restriction to an arbitrary fixed rational subspace.
The ambient dimension and the heights of a basis do not enter the bound.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset

variable {ι κ K : Type} [Field K] [Fintype ι] [Fintype κ] [DecidableEq κ]
  {q k : ℕ} [Fact q.Prime] {c : ℝ}

theorem defect_congr (W : Matrix ι κ K) (D : Matrix ι ι K) {L : Matrix κ κ K}
    (h : L.det ≠ 0) :
    defect (restrictForm (W*L) D) = defect (restrictForm W D) := by
  have he : restrictForm (W*L) D = Lᵀ * restrictForm W D * L := by
    simp only [restrictForm,transpose_mul,Matrix.mul_assoc]
  have hr := rank_defect (restrictForm (W*L) D)
  rw [he,rank_mul_eq_left_of_det_ne_zero _ _ h,
    rank_mul_eq_right_of_det_ne_zero _ _ (by rwa [det_transpose])] at hr
  rw [he]
  exact Nat.add_left_cancel (hr.trans (rank_defect (restrictForm W D)).symm)

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem binary_transpose (A : Sample ι) : (binary K A)ᵀ = binary K A :=
  Matrix.ext fun _ _ => binary_symm _ _ _

variable [DecidableEq ι]

theorem normalized_tail (e : κ ↪ ι) (W : Matrix ι κ K) (hw : W.submatrix e id = 1)
    (h : ∀ T : Matrix κ κ K, Tᵀ = T → prob (fun B => k ≤ defect (binary K B + T)) ≤ c) :
    prob (fun A => k ≤ defect (restrictForm W (binary K A))) ≤ c := by
  apply prob_randomize_le _ (principalFlip e)
  intro A
  let T := restrictForm W (binary K A) - binary K (sub A e)
  have hs : Tᵀ = T := by
    unfold T
    rw [transpose_sub,restrict_symm W (binary_transpose _),binary_transpose]
  refine le_trans ?_ (h T hs)
  exact (prob_equiv (principalRead e A) (fun b => by rw [restrict_change e W hw])).le

theorem compression_mod (W : Matrix ι κ K) (e : κ ↪ ι)
    (hw : (W.submatrix e id).det ≠ 0)
    (h : ∀ T : Matrix κ κ K, Tᵀ = T → prob (fun B => k ≤ defect (binary K B + T)) ≤ c) :
    prob (fun A => k ≤ defect (restrictForm W (binary K A))) ≤ c := by
  let G := W.submatrix e id
  have hG : G⁻¹.det ≠ 0 := left_ne_zero_of_mul
    ((det_nonsing_inv_mul_det G (isUnit_iff_ne_zero.mpr hw)).trans_ne one_ne_zero)
  have he : (W * G⁻¹).submatrix e id = 1 := by
    rw [submatrix_mul W _ e id id Function.bijective_id,submatrix_id_id]
    exact mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hw)
  refine le_trans ?_ (normalized_tail e _ he h)
  exact (prob_congr (fun A => by rw [defect_congr W _ hG])).le

noncomputable def compressionTail (W : Matrix ι κ ℤ) (k : ℕ) : ℝ :=
  prob (fun A => k ≤ defect (restrictForm (W.map (Int.castRingHom ℝ)) (bits A)))

theorem compression_transfer (W : Matrix ι κ ℤ)
    (hw : Function.Injective (W.map (Int.castRingHom ℝ)).mulVec)
    (h : ∀ T : Matrix κ κ (ZMod q), Tᵀ = T →
      prob (fun B => k ≤ defect (binary (ZMod q) B + T)) ≤ c) :
    compressionTail W k ≤ c := by
  obtain ⟨P,L,he,hl,hp⟩ := primitive_of_real W hw
  obtain ⟨e,he'⟩ := hp q
  refine le_trans ?_ (compression_mod _ e he' h)
  apply prob_mono
  intro A hA
  have hl' : ((Int.castRingHom ℝ).mapMatrix L).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hl
  change k ≤ defect (restrictForm (W.map (Int.castRingHom ℝ)) (bits A)) at hA
  rw [RingHom.mapMatrix_apply] at hl'
  rw [he,Matrix.map_mul,defect_congr _ _ hl'] at hA
  have hd := defect_mod_ge q (Pᵀ * intBits A * P)
  simp only [RingHom.mapMatrix_apply,Matrix.map_mul] at hd
  rw [← cast_bits] at hA
  rw [← cast_binary]
  exact hA.trans hd

end Bernoulli
