module

public import Bernoulli.SmallBorder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A quadratic exponential tail for a contracted subspace

Only principal minors and independent bits are used. The variable T
is the square of the cutoff in the singular values.
-/

@[expose] public section

namespace Bernoulli.Bulk

open Module Matrix Sum Finset

variable {n m r k : ℕ} {T a : ℝ}

theorem distinguish (h : (n+1:ℝ)*a ≤ m) (hd : 20*m ≤ r)
    {A : Sample (Fin (n+1))} (hA : ManySmall T (r+1) A) :
    ∃ i ∈ (univ : Finset (Fin (n+1))), Distinguished T a r (relabel (moveFirst i) A) := by
  obtain ⟨V,hr,hv⟩ := hA
  have he : (Fintype.card (Fin (n+1)):ℝ)*a ≤ finrank ℝ V := by
    rw [Fintype.card_fin,Nat.cast_succ]
    exact h.trans (Nat.cast_le.mpr (by omega))
  obtain ⟨i,v,hv',he',hi⟩ := leverage he (by omega)
  refine ⟨i,mem_univ _,ManySmall.reindex ⟨V,hr,hv⟩ _,v ∘ moveFirst i,?_,?_,?_⟩
  · rw [reindex_mul,energy_comp,energy_comp]
    exact hv v hv'
  · rw [energy_comp,Function.comp_apply,moveFirst_inl,he']
  · rwa [Function.comp_apply,moveFirst_inl]

theorem distinguished_prob (ht : 0 ≤ T) (ha : 0 < a) (hm : 4*T ≤ m*a*a)
    (hs : (n:ℝ) * a ≤ m) (hd : 20*m ≤ r) :
    prob (Distinguished (I := Fin n) T a r) ≤ (1/2:ℝ)^m * prob (ManySmall (I := Fin n) T r) := by
  have he : prob (Distinguished (I := Fin n) T a r) = mean (fun B : Sample (Fin n) =>
      prob (fun u => Distinguished T a r (border B u))) := by
    rw [← prob_prod (fun B : Sample (Fin n) => fun u => Distinguished T a r (border B u))]
    apply prob_equiv (borderEquiv (Fin n))
    intro A
    change _ ↔ Distinguished T a r (border (core A) (row (inl ()) A))
    rw [border_core]
  rw [he,prob_eq_mean (ManySmall _ _),← mean_const_mul]
  exact mean_mono (distinguished_row ht ha hm (by rwa [Fintype.card_fin]) hd)

theorem bulk_step (ht : 0 ≤ T) (ha : 0 < a) (hm : 4*T ≤ m*a*a)
    (hs : (n+1:ℝ) * a ≤ m) (hd : 20*m ≤ r) :
    prob (ManySmall (I := Fin (n+1)) T (r+1)) ≤
      (n+1:ℝ) * ((1/2:ℝ)^m * prob (ManySmall (I := Fin n) T r)) := by
  let E := fun (i : Fin (n+1)) A => Distinguished T a r (relabel (moveFirst i) A)
  have hh : (n:ℝ) * a ≤ m :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha.le).trans hs
  have h := prob_union_le univ E _ (fun i _ =>
    (prob_equiv (relabel (moveFirst i)) (Q := Distinguished T a r) (P := E i)
      (fun _ => Iff.rfl)).le.trans (distinguished_prob ht ha hm hh hd))
  rw [card_univ,Fintype.card_fin,Nat.cast_succ] at h
  exact (prob_mono fun _ hA => distinguish hs hd hA).trans h

theorem bulk_tail (ht : 0 ≤ T) (ha : 0 < a) (hm : 4*T ≤ m*a*a)
    (hs : (n:ℝ) * a ≤ m) (hn : n ≤ 2^(m/2)) (k : ℕ) :
    prob (ManySmall (I := Fin n) T (20*m+k)) ≤ (1/2:ℝ)^((m/2)*k) := by
  induction k generalizing n with
  | zero =>
    rw [mul_zero,pow_zero]
    exact prob_le_one _
  | succ k ih =>
    rcases n with _|n
    · rw [prob_of_empty (P := ManySmall (I := Fin 0) T (20*m+(k+1))) (by
        rintro _ ⟨V,hv,_⟩
        have hh := V.finrank_le
        rw [finrank_pi,Fintype.card_fin] at hh
        omega)]
      positivity
    rw [Nat.cast_succ] at hs
    have h1 := ih ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ha.le).trans hs)
      ((Nat.le_succ n).trans hn)
    refine (bulk_step ht ha hm hs (Nat.le_add_right _ k)).trans ?_
    have h2 : (n+1:ℝ) * (1/2:ℝ)^m ≤ (1/2:ℝ)^(m/2) := by
      rw [_root_.one_div_pow,_root_.one_div_pow,← div_eq_mul_one_div,div_le_div_iff₀ (by positivity)
        (by positivity),one_mul]
      have he : (n+1)*2^(m/2) ≤ 2^m := by
        refine (Nat.mul_le_mul_right _ hn).trans ?_
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
      exact_mod_cast he
    rw [← mul_assoc,Nat.mul_succ,pow_add,mul_comm _ ((1/2:ℝ)^(m/2))]
    exact mul_le_mul h2 h1 (prob_nonneg _) (by positivity)

end Bernoulli.Bulk
