module

public import Bernoulli.ProductSpan
import Mathlib.Tactic.Positivity

/-!
# Modular atoms at the product of two primes

A vector whose two projections are dense generates the full cyclic
group after the selected coordinates are removed.
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix ZMod

structure PairRange (p q m l k n : ℕ) : Prop where
  left : MixRange p m k n
  right : MixRange q l k n
  seeds : 2 * seedSize (3*(m+l)) ≤ n/128
  slack : 2*(5*(m+l) + 2*k) ≤ n

variable {p q m l k n : ℕ}

theorem PairRange.mono {n' : ℕ} (h : PairRange p q m l k n) (hn : n ≤ n') :
    PairRange p q m l k n' :=
  ⟨h.left.mono hn,h.right.mono hn,h.seeds.trans (by omega),h.slack.trans hn⟩

theorem PairRange.size (h : PairRange p q m l k n) : p*q ≤ 2^(5*(m+l)) := by
  rw [mul_add,pow_add]
  exact Nat.mul_le_mul h.left.field.2.2 h.right.field.2.2

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem map_binary {a b : ℕ} (f : ZMod a →+* ZMod b) (A : Sample ι) :
    (binary (ZMod a) A).map f = binary (ZMod b) A := by
  ext i j
  rw [Matrix.map_apply,binary_apply,binary_apply]
  cases A s(i,j) <;> simp

omit [DecidableEq ι] in
theorem project_solution {a b : ℕ} (f : ZMod a →+* ZMod b)
    {T : Matrix ι ι (ZMod a)} {A : Sample ι} {v z : ι → ZMod a}
    (he : (binary (ZMod a) A + T) *ᵥ v = z) :
    (binary (ZMod b) A + T.map f) *ᵥ (f ∘ v) = f ∘ z := by
  have hh : (binary (ZMod a) A + T).map f = (binary (ZMod a) A).map f + T.map f := by
    ext i j
    simp
  funext i
  rw [Function.comp_apply,← he,RingHom.map_mulVec,hh,map_binary]

variable [Fact p.Prime] [Fact q.Prime]

theorem PairRange.cost (h : PairRange p q m l k n) : Costed (p*q) (seedSize (3*(m+l))) :=
  product_costed h.left.field h.right.field (by unfold seedSize batch; omega)
    (by unfold seedSize batch; omega)

theorem product_dense (h : PairRange p q m l k (Fintype.card ι))
    (T : Matrix ι ι (ZMod (p*q))) (z : ι → ZMod (p*q)) :
    prob (fun A => ∃ v : ι → ZMod (p*q), Wide (Fintype.card ι / 128) v ∧
      Peaked v ∧ (binary (ZMod (p*q)) A + T) *ᵥ v = z) ≤ (1/4:ℝ)^Fintype.card ι := by
  classical
  let V := univ.filter fun v : ι → ZMod (p*q) => Wide (Fintype.card ι / 128) v ∧ Peaked v
  let P := fun v => Equations v (z - T *ᵥ v)
  have hq : 65536 ≤ p*q := h.right.large.trans (Nat.le_mul_of_pos_left _ (Fact.out : p.Prime).pos)
  have hv : Controlled V := controlled_product (fun x => fast x ^ smoothPower)
    (fun x => pow_nonneg (fast_range x).1 _) (fun x => pow_le_one₀ (fast_range x).1 (fast_range x).2)
    (fast_smooth hq) V (fun _ hx => (mem_filter.mp hx).2.2)
  refine le_trans ?_ ((prob_union_le_sum V P).trans
    (cyclic_atom_sum h.cost (h.size.trans (Nat.pow_le_pow_right (by decide) (by omega)))
      h.seeds V (fun v => z - T *ᵥ v) hv (fun _ hx => (mem_filter.mp hx).2.1)))
  apply prob_mono
  rintro A ⟨v,ha,hr,he⟩
  exact ⟨v,mem_filter.mpr ⟨mem_univ _,ha,hr⟩,affine_iff.mp he⟩

def PairPeak (T : Matrix ι ι (ZMod (p*q))) (z : ι → ZMod (p*q)) (A : Sample ι) : Prop :=
  ∃ v : ι → ZMod (p*q), leftMod p q ∘ v ≠ 0 ∧ rightMod p q ∘ v ≠ 0 ∧ Peaked v ∧
    (binary (ZMod (p*q)) A + T) *ᵥ v = z

theorem product_peak (h : PairRange p q m l k (Fintype.card ι))
    (T : Matrix ι ι (ZMod (p*q))) (z : ι → ZMod (p*q)) :
    prob (PairPeak T z) ≤ (3/5:ℝ)^Fintype.card ι + ((3/5:ℝ)^Fintype.card ι +
      (1/4:ℝ)^Fintype.card ι) := by
  let f := leftMod p q
  let g := rightMod p q
  have hu := affine_sparse_all (T.map f) (f ∘ z)
  have hv := affine_sparse_all (T.map g) (g ∘ z)
  refine le_trans ?_ ((prob_or_le _ _).trans
    (add_le_add hu ((prob_or_le _ _).trans (add_le_add hv (product_dense h T z)))))
  apply prob_mono
  rintro A ⟨v,hf,hg,hr,he⟩
  rcases le_or_gt #(active (f ∘ v)) (Fintype.card ι / 128) with h1|h1
  · exact Or.inl ⟨_,project_solution f he,active_pos hf,h1⟩
  rcases le_or_gt #(active (g ∘ v)) (Fintype.card ι / 128) with h2|h2
  · exact Or.inr (Or.inl ⟨_,project_solution g he,active_pos hg,h2⟩)
  exact Or.inr (Or.inr ⟨v,product_wide h1 h2,hr,he⟩)

end Bernoulli
