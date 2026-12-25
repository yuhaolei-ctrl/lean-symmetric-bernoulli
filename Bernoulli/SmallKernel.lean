module

public import Bernoulli.Height
import Mathlib.Tactic.Positivity

/-!
# No small integer kernel direction at the leading scale

A union bound over integer coefficient vectors is evaluated by the atom
sum for large supports. Small supports use the independent three-bit bound
and require no bound on the height.
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix Filter Topology

/-- Integer vectors in the real coordinate space. -/
def realVec {ι : Type} (v : ι → ℤ) : ι → ℝ := fun i => (v i : ℝ)

/-- Existence of a nonzero integer kernel vector bounded coordinatewise by M. -/
def LowKernel {ι : Type} [Fintype ι] (M : ℕ) (B : Sample ι) : Prop :=
  ∃ v : ι → ℤ, v ≠ 0 ∧ (∀ i, |v i| ≤ (M : ℤ)) ∧ realVec v ∈ nullSpace B

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
theorem realVec_ne_zero {v : ι → ℤ} (hv : v ≠ 0) : realVec v ≠ 0 := by
  intro he
  apply hv
  funext i
  exact_mod_cast (show (v i:ℝ) = 0 from congrFun he i)

theorem int_mulVec (v : ι → ℤ) (B : Sample ι) (i : ι) :
    (bits B *ᵥ realVec v) i = ((walk v univ (row i B) : ℤ) : ℝ) := by
  unfold mulVec dotProduct walk
  rw [Int.cast_sum]
  apply sum_congr rfl
  intro j _
  simp only [bits_apply,row,realVec]
  cases B s(i,j) <;> simp

theorem int_mem_nullSpace_iff (v : ι → ℤ) (B : Sample ι) :
    realVec v ∈ nullSpace B ↔ Equations v 0 B := by
  rw [mem_nullSpace,funext_iff]
  simp only [Equations,int_mulVec,Pi.zero_apply,Int.cast_eq_zero]

theorem outside_of_supp {v : ι → ℤ} {k : ℕ} (hk : k < #(supp (realVec v))) :
    Outside k v := by
  intro S hs
  obtain ⟨i,hi,hne⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hs hk)
  exact ⟨i,hne,by simpa [realVec] using (mem_supp.mp hi)⟩

/-- The atom estimate holds uniformly for every choice of right hand side. -/
theorem int_atom_sum {n m : ℕ} (hl : 68719476736 * (m+2)^2 ≤ n) (hu : n ≤ 2^m)
    (V : Finset (Fin n → ℤ)) (z : (Fin n → ℤ) → Fin n → ℤ)
    (hb : ∀ v ∈ V, ∀ i, |v i| ≤ ((2^m:ℕ):ℤ))
    (hs : ∀ v ∈ V, n/128 < #(supp (realVec v))) :
    ∑ v ∈ V, prob (Equations v (z v)) ≤ (1/4 : ℝ)^n := by
  obtain ⟨hk,hk',ha⟩ := seed_cost hl
  have he := atom_sum V (box (2^m)) (zero_box _) z (seedSize m)
    (fun v hv i => mem_box.mpr (hb v hv i))
    (fun v hv => collision_box hu (fun i => mem_box.mpr (hb v hv i)))
    (fun v hv => outside_of_supp (lt_of_le_of_lt hk (hs v hv)))
    (by simpa using hk') (by simpa using ha)
  simpa using he

theorem low_kernel_bound {n m : ℕ} (hl : 68719476736 * (m+2)^2 ≤ n) (hu : n ≤ 2^m) :
    prob (fun B : Sample (Fin n) => ¬TrivialRows B ∧ LowKernel (2^m) B) ≤
      (9/20 : ℝ)^n + (1/4 : ℝ)^n := by
  classical
  let V := (Fintype.piFinset (fun _ : Fin n => box (2^m))).filter
    (fun v => n/128 < #(supp (realVec v)))
  let P := fun v : Fin n → ℤ => Equations v 0
  have h : prob (fun B : Sample (Fin n) => ¬TrivialRows B ∧ LowKernel (2^m) B) ≤
      prob (fun B => Sparse (n/128) B ∨ ∃ v ∈ V, P v B) := by
    apply prob_mono
    rintro B ⟨ht,v,hne,hb,hv⟩
    by_cases hs : n/128 < #(supp (realVec v))
    · right
      exact ⟨v,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
        (fun i => mem_box.mpr (hb i)),hs⟩,(int_mem_nullSpace_iff v B).mp hv⟩
    · exact Or.inl ⟨ht,realVec v,hv,realVec_ne_zero hne,not_lt.mp hs⟩
  refine (h.trans (prob_or_le _ _)).trans (add_le_add (sparse_exp n)
    ((prob_union_le_sum V P).trans ?_))
  exact int_atom_sum hl hu V (fun _ => 0)
    (fun v hv i => mem_box.mp (Fintype.mem_piFinset.mp (mem_filter.mp hv).1 i))
    (fun _ hv => (mem_filter.mp hv).2)

theorem low_kernel_exp :
    ∀ᶠ n in atTop, prob (fun B : Sample (Fin n) => ¬TrivialRows B ∧ LowKernel (height n) B)
      ≤ (9/20 : ℝ)^n + (1/4 : ℝ)^n := by
  exact eventual_height_parameters.mono fun _ h => low_kernel_bound h.1 h.2

end Bernoulli
