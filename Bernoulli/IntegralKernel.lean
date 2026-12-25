module

public import Bernoulli.SmallKernel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A primitive integral generator for a real kernel line

Use a smallest positive value of one fixed coordinate of an integral kernel
vector. Integer division shows that every integral vector in the line is
an integral multiple of this generator.
-/

@[expose] public section

namespace Bernoulli

open Matrix

variable {ι : Type}

/-- The same zero-one matrix, now over the integers. -/
def intBits (A : Sample ι) : Matrix ι ι ℤ :=
  Matrix.of fun i j => pick 1 (A s(i,j))

theorem cast_bits [Fintype ι] [DecidableEq ι] (A : Sample ι) :
    (Int.castRingHom ℝ).mapMatrix (intBits A) = bits A := by
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
    intBits,Matrix.of_apply,bits_apply]
  cases A s(i,j) <;> simp

theorem cast_det [Fintype ι] [DecidableEq ι] (A : Sample ι) :
    ((intBits A).det : ℝ) = (bits A).det := by
  rw [← cast_bits, ← RingHom.map_det]
  rfl

theorem realVec_sub (v w : ι → ℤ) : realVec (v-w) = realVec v - realVec w := by
  funext i
  simp [realVec]

theorem realVec_smul (r : ℤ) (v : ι → ℤ) :
    realVec (r • v) = (r:ℝ) • realVec v := by
  funext i
  simp [realVec]

variable [Fintype ι] {A : Sample ι}

/-- An integral generator for all lattice points of the real kernel. -/
def Generator (A : Sample ι) (u : ι → ℤ) : Prop :=
  u ≠ 0 ∧ realVec u ∈ nullSpace A ∧
    ∀ w : ι → ℤ, realVec w ∈ nullSpace A → ∃ c : ℤ, c • u = w

theorem least_coordinate (i : ι) {v : ι → ℤ} (hv : realVec v ∈ nullSpace A)
    (hi : v i ≠ 0) :
    ∃ u : ι → ℤ, realVec u ∈ nullSpace A ∧ 0 < u i ∧
      ∀ w : ι → ℤ, realVec w ∈ nullSpace A → 0 < w i → u i ≤ w i := by
  classical
  let P := fun n : ℕ => ∃ u : ι → ℤ, realVec u ∈ nullSpace A ∧ 0 < u i ∧ (u i).toNat = n
  have he : ∃ n, P n := by
    rcases lt_or_gt_of_ne hi with h|h
    · have hm : realVec (-v) ∈ nullSpace A := by
        rw [show realVec (-v) = -realVec v by funext j; simp [realVec]]
        exact (nullSpace A).neg_mem hv
      exact ⟨_, -v,hm,neg_pos.mpr h,rfl⟩
    · exact ⟨_,v,hv,h,rfl⟩
  obtain ⟨u,hu,hui,hun⟩ := Nat.find_spec he
  refine ⟨u,hu,hui,?_⟩
  intro w hw hwi
  have hn := Nat.find_min' he (m := (w i).toNat) ⟨w,hw,hwi,rfl⟩
  omega

theorem generator_exists_at (hc : corank A = 1) (i : ι) {v : ι → ℤ}
    (hv : realVec v ∈ nullSpace A) (hi : v i ≠ 0) :
    ∃ u : ι → ℤ, Generator A u ∧ 0 < u i := by
  obtain ⟨u,hu,hi',hmin⟩ := least_coordinate i hv hi
  have hne : u ≠ 0 := fun h => hi'.ne' (congrFun h i)
  refine ⟨u,⟨hne,hu,?_⟩,hi'⟩
  intro w hw
  let c := w i / u i
  let r := w - c • u
  have hr : realVec r ∈ nullSpace A := by
    rw [show r = w - c • u from rfl, realVec_sub, realVec_smul]
    exact (nullSpace A).sub_mem hw ((nullSpace A).smul_mem _ hu)
  have he : r i = w i % u i := by
    change w i - c * u i = _
    rw [mul_comm, sub_eq_iff_eq_add]
    exact (Int.emod_add_mul_ediv _ _).symm
  have hr0 : r i = 0 := by
    have h1 := Int.emod_nonneg (w i) hi'.ne'
    have h2 := Int.emod_lt_of_pos (w i) hi'
    by_contra e
    have h := hmin r hr (by omega)
    omega
  obtain ⟨a,ha⟩ := kernel_multiple hc hu (realVec_ne_zero hne) hr
  have hia := congrFun ha i
  simp only [Pi.smul_apply,smul_eq_mul,realVec,hr0,Int.cast_zero] at hia
  have ha0 : a = 0 := (mul_eq_zero.mp hia).resolve_right (by exact_mod_cast hi'.ne')
  rw [ha0,zero_smul] at ha
  have hzero : r = 0 := by
    by_contra h
    exact realVec_ne_zero h ha.symm
  exact ⟨c,(sub_eq_zero.mp hzero).symm⟩

variable [DecidableEq ι]

theorem int_adj_mem (hs : BitSingular A) (i : ι) :
    realVec ((intBits A).adjugate.col i) ∈ nullSpace A := by
  have hc : realVec ((intBits A).adjugate.col i) = (bits A).adjugate.col i := by
    rw [← cast_bits,← RingHom.map_adjugate]
    rfl
  rw [hc,mem_nullSpace,← Matrix.col_mul_eq_mulVec_col,mul_adjugate,
    show (bits A).det = 0 from hs,zero_smul]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem intBits_symmetric (A : Sample ι) : (intBits A)ᵀ = intBits A := by
  ext i j
  simp only [transpose_apply,intBits,Matrix.of_apply]
  rw [Sym2.eq_swap]

theorem Generator.adjugate {u : ι → ℤ} (h : Generator A u) (hs : BitSingular A) :
    ∃ g : ℤ, ∀ i j, (intBits A).adjugate i j = g * u i * u j := by
  choose c hc using fun j => h.2.2 _ (int_adj_mem hs j)
  have hentry (i j : ι) : (intBits A).adjugate i j = c j * u i := (congrFun (hc j) i).symm
  obtain ⟨i,hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! he
    exact h.1 (funext he)
  have hv : u i • c = (intBits A).adjugate.col i := by
    funext j
    change u i * c j = (intBits A).adjugate j i
    have e : ((intBits A).adjugate)ᵀ = (intBits A).adjugate := by
      rw [adjugate_transpose,intBits_symmetric]
    rw [← transpose_apply (intBits A).adjugate i j,e,hentry,mul_comm]
  have hz : realVec c ∈ nullSpace A := by
    apply ((nullSpace A).smul_mem_iff (show (u i:ℝ) ≠ 0 by exact_mod_cast hi)).mp
    rw [← realVec_smul,hv]
    exact int_adj_mem hs i
  obtain ⟨g,hg⟩ := h.2.2 c hz
  refine ⟨g,fun i j => ?_⟩
  rw [hentry,← hg,Pi.smul_apply,smul_eq_mul]
  ring

end Bernoulli
