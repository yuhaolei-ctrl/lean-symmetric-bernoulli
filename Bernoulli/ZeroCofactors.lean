module

public import Bernoulli.HugeTails
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A maximum off-diagonal cofactor when all principal cofactors vanish
-/

@[expose] public section

namespace Bernoulli.Profile

open Finset

namespace Edge

open Real Parity Filter

variable {n m l u t j : ℕ}

open Matrix Sum

variable {D : Sample (Fin (m+2))}

theorem diagonal_zero (h : ¬ HasMinor D) (i : Fin (m+2)) : (bits D).adjugate i i = 0 := by
  have he : BitSingular (minorAt i D) :=
    Classical.byContradiction fun hi => h ⟨i,hi⟩
  have hb : bits (minorAt i D) = (bits D).submatrix i.succAbove i.succAbove := by
    ext j k
    simp only [minorAt,bits_apply,submatrix_apply,core_apply,relabel_apply,moveFirst_inr]
  rw [adjugate_fin_succ_eq_det_submatrix,← two_mul,pow_mul,neg_one_sq,one_pow,one_mul,← hb]
  exact he

theorem symmetric_adj (D : Sample (Fin (m+2))) (i j : Fin (m+2)) :
    (bits D).adjugate i j = (bits D).adjugate j i := by
  have he : (bits D).adjugateᵀ = (bits D).adjugate := by rw [adjugate_transpose,bits_symmetric]
  exact congrFun (congrFun he j) i

def Dominates (D : Sample (Fin (m+2))) (i j : Fin (m+2)) :=
  (bits D).adjugate j i ≠ 0 ∧ ∀ k, |(bits D).adjugate k i| ≤ |(bits D).adjugate j i|

theorem peak_pair (hd : ¬BitSingular D) (h : ¬HasMinor D) :
    ∃ i j, i ≠ j ∧ Dominates D i j ∧ Dominates D j i := by
  let M := (bits D).adjugate
  obtain ⟨p,_,hp⟩ := exists_max_image univ (fun p : Fin (m+2) × Fin (m+2) =>
    |M p.1 p.2|) univ_nonempty
  obtain ⟨i,j⟩ := p
  have hh (k l) : |M k l| ≤ |M i j| := hp (k,l) (mem_univ _)
  have ht : (bits D).adjugate i j ≠ 0 := by
    intro hz
    have he : M = 0 := by
      ext k l
      exact abs_nonpos_iff.mp ((hh k l).trans_eq (by rw [show M i j = 0 from hz,abs_zero]))
    have hu := mul_adjugate (bits D)
    rw [show (bits D).adjugate = 0 from he] at hu
    have hi := congrFun (congrFun hu i) i
    simp only [Matrix.mul_zero,Matrix.zero_apply,Matrix.smul_apply,Matrix.one_apply_eq,
      smul_eq_mul,mul_one] at hi
    exact hd hi.symm
  have hne : i ≠ j := fun hij => ht (hij ▸ diagonal_zero h i)
  exact ⟨i,j,hne,⟨by rwa [symmetric_adj D j],fun k => by
    rw [symmetric_adj D j i]; exact hh k i⟩,ht,fun k => hh k j⟩

end Edge

end Bernoulli.Profile
