module

public import Bernoulli.BadStep
import Mathlib.Tactic.Positivity

/-!
# A recursive estimate for the corank of a shifted sample
-/

@[expose] public section

namespace Bernoulli

open Matrix Sum Finset

variable {ι K : Type} [Field K]

def exposeBorder (ι : Type) : Sample (Unit ⊕ ι) ≃ Bool × Sample ι × (ι → Bool) where
  toFun A := (A s(inl (),inl ()),core A,cross (headRow A))
  invFun p := border p.2.1 (pack p.1 p.2.2)
  left_inv A := by
    change border (core A) (pack (headRow A (inl ())) (cross (headRow A))) = A
    rw [pack_cross]
    exact border_core A
  right_inv p := by
    simp [headRow]
    rfl

def unborder (T : Matrix (Unit ⊕ ι) (Unit ⊕ ι) K) : Matrix ι ι K :=
  T.submatrix inr inr

omit [Field K] in
theorem submatrix_symm {κ : Type} {T : Matrix ι ι K} (hs : Tᵀ = T) (f : κ → ι) :
    (T.submatrix f f)ᵀ = T.submatrix f f := by rw [transpose_submatrix,hs]

theorem binary_augment {K : Type} [Ring K] (T : Matrix (Unit ⊕ ι) (Unit ⊕ ι) K) (hs : Tᵀ = T)
    (A : Sample ι) (x : ι → Bool) (b : Bool) :
    binary K (border A (pack b x)) + T =
      augment (binary K A + unborder T)
        (wordVec K x + fun i => T (inl ()) (inr i))
        (pick 1 b + T (inl ()) (inl ())) := by
  ext i j
  rcases i with ⟨⟨⟩⟩ | i <;> rcases j with ⟨⟨⟩⟩ | j <;> try rfl
  change _ + T (inr i) (inl ()) = _ + T (inl ()) (inr i)
  rw [← transpose_apply T (inl ()) (inr i),hs]
  rfl

variable [Fintype ι] [DecidableEq ι] {q m k : ℕ} [Fact q.Prime]

noncomputable def defectProb (T : Matrix ι ι K) (r : ℕ) : ℝ :=
  prob (fun A => r < defect (binary K A + T))

set_option maxHeartbeats 500000 in
theorem defect_step (h : FieldRange q m) (hn : 2 * seedSize m ≤ Fintype.card ι / 128)
    (hk : 4*k ≤ m) (T : Matrix (Unit ⊕ ι) (Unit ⊕ ι) (ZMod q)) (hs : Tᵀ = T) (r : ℕ) :
    defectProb T r ≤ defectProb (unborder T) (r+1) + 5 * (1/2:ℝ)^k := by
  let D := fun A => binary (ZMod q) A + unborder T
  let t := fun i => T (inl ()) (inr i)
  let a := fun b => pick 1 b + T (inl ()) (inl ())
  let R := fun (b : Bool) (p : Sample ι × (ι → Bool)) =>
    r < defect (augment (D p.1) (wordVec (ZMod q) p.2 + t) (a b))
  have he : defectProb T r = mean (fun b => prob (R b)) := by
    rw [← prob_prod R]
    symm
    apply prob_equiv (exposeBorder ι).symm
    rintro ⟨b,A,x⟩
    change R b (A,x) ↔ r < defect (binary (ZMod q) (border A (pack b x)) + T)
    rw [binary_augment T hs]
  rw [he]
  refine le_trans (mean_mono (g := fun _ => defectProb (unborder T) (r+1) +
    5 * (1/2:ℝ)^k) ?_) (mean_const _).le
  intro b
  let P := fun A => r+1 < defect (D A)
  let Q := fun p : Sample ι × (ι → Bool) => BadStep (D p.1) t (a b) p.2
  have h1 : prob (fun p : Sample ι × (ι → Bool) => P p.1) = defectProb (unborder T) (r+1) :=
    prob_fst P
  have h2 : prob Q ≤ 5 * (1/2:ℝ)^k :=
    step_prob_bound h hn hk (unborder T) (submatrix_symm hs inr) t (a b)
  refine le_trans ?_ ((prob_or_le _ _).trans (add_le_add h1.le h2))
  apply prob_mono
  intro p hp
  by_cases he : r+1 < defect (D p.1)
  · exact Or.inl he
  right
  have hx : r < defect (augment (D p.1) (wordVec (ZMod q) p.2 + t) (a b)) := hp
  exact ⟨lt_of_le_of_lt (Nat.zero_le r) hx, (not_lt.mp he).trans (Nat.succ_le_of_lt hx)⟩

omit [DecidableEq ι] in
theorem defectProb_relabel {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ ≃ ι)
    (T : Matrix ι ι K) (r : ℕ) : defectProb T r = defectProb (T.submatrix e e) r := by
  apply prob_equiv (relabel e)
  intro A
  rw [← defect_relabel e]
  rfl

end Bernoulli
