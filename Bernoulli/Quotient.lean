module

public import Bernoulli.FourierBound
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Coordinates of a quotient

Select a basis from the images of the coordinate vectors. In this
presentation a prescribed set of columns of the quotient map is the
identity, and the dual map retains all corresponding coordinates.
-/

@[expose] public section

namespace Bernoulli

open Module Finset

variable {K ι : Type} [Field K] [Fintype ι] {k : ℕ}

noncomputable def codim (V : Submodule K (ι → K)) : ℕ :=
  finrank K ((ι → K) ⧸ V)

theorem codim_add_dim (V : Submodule K (ι → K)) :
    codim V + finrank K V = Fintype.card ι := by
  rw [codim,Submodule.finrank_quotient_add_finrank,finrank_pi]

/-- Normalized representation of the equations defining a subspace. -/
structure QuotientChart (V : Submodule K (ι → K)) (k : ℕ) where
  form : (ι → K) →ₗ[K] (Fin k → K)
  kernel : LinearMap.ker form = V
  pos : Fin k ↪ ι
  pivot : ∀ j, form (Pi.basisFun K ι (pos j)) = Pi.single j 1

theorem chart_exists (V : Submodule K (ι → K)) :
    Nonempty (QuotientChart V (codim V)) := by
  classical
  let b := Pi.basisFun K ι
  let a := V.mkQ ∘ b
  obtain ⟨κ,u,hu,hspan,hlin⟩ := exists_linearIndependent' K a
  let := hlin.finite
  let := Fintype.ofFinite κ
  have hfull : Submodule.span K (Set.range (a ∘ u)) = ⊤ := by
    rw [hspan,show Set.range a = V.mkQ '' Set.range b from (Set.range_comp _ _),
      ← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_mkQ]
  let c := Basis.mk hlin hfull.ge
  let e := Fintype.equivFinOfCardEq (show Fintype.card κ = codim V from
    (finrank_eq_card_basis c).symm)
  let d := c.reindex e
  let f := d.equivFun.toLinearMap.comp V.mkQ
  have hf : LinearMap.ker f = V := by
    ext x
    change d.equivFun (V.mkQ x) = 0 ↔ x ∈ V
    rw [map_eq_zero_iff _ d.equivFun.injective,← LinearMap.mem_ker,V.ker_mkQ]
  refine ⟨f,hf,⟨u ∘ e.symm,hu.comp e.symm.injective⟩,?_⟩
  intro j
  have hp : V.mkQ (b (u (e.symm j))) = d j := by
    simp only [d,Basis.reindex_apply,c,Basis.mk_apply,a,Function.comp_apply]
  change d.equivFun (V.mkQ (b (u (e.symm j)))) = _
  rw [hp]
  funext l
  rw [Basis.equivFun_self]
  by_cases he : j = l <;> simp [he,Ne.symm]

variable {V : Submodule K (ι → K)}

noncomputable def QuotientChart.dual (Q : QuotientChart V k) (v : Fin k → K) : ι → K :=
  fun i => v ⬝ᵥ Q.form (Pi.basisFun K ι i)

theorem QuotientChart.dual_add (Q : QuotientChart V k) (v w : Fin k → K) :
    Q.dual (v+w) = Q.dual v + Q.dual w := by
  funext i
  exact add_dotProduct _ _ _

theorem QuotientChart.dual_pos (Q : QuotientChart V k) (v : Fin k → K) :
    Q.dual v ∘ Q.pos = v := by
  funext j
  simp only [Function.comp_apply,dual,Q.pivot,dotProduct_single,mul_one]

theorem form_expansion {κ : Type} (f : (ι → K) →ₗ[K] (κ → K)) (x : ι → K) :
    f x = ∑ i, x i • f (Pi.basisFun K ι i) := by
  simp_rw [← map_smul f]
  rw [← map_sum]
  congr 1
  classical
  have he (i : ι) : x i • Pi.basisFun K ι i = Pi.single i (x i) := by
    ext j
    by_cases h : j = i <;> simp [h]
  simp_rw [he]
  exact (univ_sum_single x).symm

theorem QuotientChart.dual_dot (Q : QuotientChart V k) (v : Fin k → K) (x : ι → K) :
    v ⬝ᵥ Q.form x = ∑ i, Q.dual v i * x i := by
  rw [form_expansion Q.form x,dotProduct_sum]
  exact sum_congr rfl fun i _ => by rw [dotProduct_smul,smul_eq_mul,mul_comm]; rfl

theorem QuotientChart.mem_iff (Q : QuotientChart V k) (x : ι → K) :
    x ∈ V ↔ Q.form x = 0 := by
  rw [← LinearMap.mem_ker,Q.kernel]

end Bernoulli
