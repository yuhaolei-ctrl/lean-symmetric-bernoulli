module

public import Bernoulli.Saturation

/-!
# Independent bits in a compression of a symmetric form

Changing a principal block does not affect any other entry. If the
selected rows of the coordinate matrix form the identity, the compressed
matrix changes by exactly the same block difference.
-/

@[expose] public section

namespace Bernoulli

open Matrix Finset

variable {ι κ K : Type} [Field K]

noncomputable def principalFlip (e : κ ↪ ι) (b : Sample κ) : Sample ι ≃ Sample ι :=
  xorWord (Function.extend (Sym2.map e) b (fun _ => false))

def principalRead (e : κ ↪ ι) (A : Sample ι) : Sample κ ≃ Sample κ := xorWord (sub A e)

theorem principal_sub (e : κ ↪ ι) (b : Sample κ) (A : Sample ι) :
    sub (principalFlip e b A) e = principalRead e A b := by
  funext p
  change (A (Sym2.map e p) ^^ Function.extend (Sym2.map e) b (fun _ => false) (Sym2.map e p)) =
    (b p ^^ A (Sym2.map e p))
  rw [(Sym2.map.injective e.injective).extend_apply,Bool.xor_comm]

theorem principal_off (e : κ ↪ ι) (b : Sample κ) (A : Sample ι) {i j : ι}
    (h : i ∉ Set.range e ∨ j ∉ Set.range e) :
    principalFlip e b A s(i,j) = A s(i,j) := by
  have hn : ¬∃ p, Sym2.map e p = s(i,j) := by
    rintro ⟨p,hp⟩
    induction p using Sym2.inductionOn with
    | _ a b =>
      rw [Sym2.map_mk,Sym2.eq_iff] at hp
      rcases hp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
        exact h.elim (fun hx => hx (Set.mem_range_self _)) (fun hx => hx (Set.mem_range_self _))
  change (A s(i,j) ^^ Function.extend (Sym2.map e) b (fun _ => false) s(i,j)) = _
  rw [Function.extend_apply' _ _ _ hn,Bool.xor_false]

variable [Fintype ι] [Fintype κ]

/-- Matrix of the restricted bilinear form. -/
def restrictForm (W : Matrix ι κ K) (D : Matrix ι ι K) : Matrix κ κ K := Wᵀ * D * W

omit [Fintype κ] in
theorem restrict_symm (W : Matrix ι κ K) {D : Matrix ι ι K} (h : Dᵀ = D) :
    (restrictForm W D)ᵀ = restrictForm W D := by
  rw [restrictForm,transpose_mul,transpose_mul,transpose_transpose,h,Matrix.mul_assoc]

omit [Fintype κ] in
theorem restrict_sub (W : Matrix ι κ K) (A B : Matrix ι ι K) :
    restrictForm W (A-B) = restrictForm W A - restrictForm W B := by
  simp only [restrictForm,Matrix.mul_sub,Matrix.sub_mul]

theorem restrict_support (e : κ ↪ ι) (W : Matrix ι κ K) (D : Matrix ι ι K)
    (hs : ∀ i j, i ∉ Set.range e ∨ j ∉ Set.range e → D i j = 0) :
    restrictForm W D = restrictForm (W.submatrix e id) (D.submatrix e e) := by
  ext i j
  simp only [restrictForm,mul_apply,transpose_apply,submatrix_apply,id_eq]
  symm
  apply Fintype.sum_of_injective e e.injective
  · intro a ha
    simp [hs _ _ (Or.inr ha)]
  intro a
  apply congrArg (fun x => x * W (e a) j)
  exact Fintype.sum_of_injective e e.injective _ _
    (fun b hb => by simp [hs b _ (Or.inl hb)]) (fun _ => rfl)

variable [DecidableEq κ]

theorem restrict_one (B : Matrix κ κ K) :
    restrictForm (1 : Matrix κ κ K) B = B := by
  rw [restrictForm,transpose_one,Matrix.one_mul,Matrix.mul_one]

theorem restrict_change (e : κ ↪ ι) (W : Matrix ι κ K) (hw : W.submatrix e id = 1)
    (b : Sample κ) (A : Sample ι) :
    restrictForm W (binary K (principalFlip e b A)) =
      binary K (principalRead e A b) + (restrictForm W (binary K A) - binary K (sub A e)) := by
  have h : ∀ i j, i ∉ Set.range e ∨ j ∉ Set.range e →
      (binary K (principalFlip e b A) - binary K A) i j = 0 := by
    intro i j hij
    simp [principal_off e b A hij]
  have he := restrict_support e W _ h
  rw [restrict_sub,hw,restrict_one] at he
  change _ = binary K (sub (principalFlip e b A) e) - binary K (sub A e) at he
  rw [principal_sub] at he
  exact sub_eq_iff_eq_add.mp he |>.trans (by abel)

end Bernoulli
