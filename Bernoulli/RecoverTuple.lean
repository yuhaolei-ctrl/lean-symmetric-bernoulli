module

public import Bernoulli.CheapRecovery
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Selecting a large common space from a dense modular fiber
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}

abbrev Seed (n u : ℕ) := Fin (seeds n u) → Fin n → Fin 5

def decode (s : Seed n u) (i : Fin (seeds n u)) (j : Fin n) : ℤ := ((s i j).val:ℤ) - 2

noncomputable def plane (s : Seed n u) := recover u (decode s)

theorem can_decode (x : Fin (seeds n u) → Fin n → ℤ)
    (h : ∀ i j, |x i j| ≤ ((2:ℕ):ℤ)) : ∃ s : Seed n u, decode s = x := by
  have he (i j) : ∃ k : Fin 5, (k.val:ℤ) - 2 = x i j := by
    have ht := abs_le.mp (h i j)
    exact ⟨⟨(x i j + 2).toNat,by omega⟩,by change ((x i j + 2).toNat:ℤ)-2 = x i j; omega⟩
  choose s hs using he
  exact ⟨s,funext fun i => funext (hs i)⟩

variable {J : Type} [Finite J] [Nonempty J] {X : J → Fin n → ℤ}

theorem choose_tuple (w : Scale n l u) (hi : Function.Injective X)
    (hx : ∀ i j, |X i j| ≤ ((2:ℕ):ℤ)) (hz : (n:ℝ) ≤ 2000*totalLog J)
    (hv : logSq V ≤ 250*n*(u:ℝ)) (hm : ∀ i, X i ∈ V) :
    ∃ s : Seed n u, target n < finrank ℤ (plane s) ∧ Close u (plane s) V := by
  let f : (Fin (seeds n u) → J) → Fin (seeds n u) → Fin n → ℤ := fun a => X ∘ a
  have hf : Function.Injective f := fun _ _ h => funext fun i => hi (congrFun h i)
  have hb (a) (i j) : |f a i j| ≤ ((2:ℕ):ℤ) := hx _ _
  by_contra! he
  have hp (a) : ∃ L : Parity.Grid (Fin n), (∀ i, f a i ∈ L) ∧
      charge (secondPrice (u^8)) L ≤ 2 * target n * log (secondPrice (u^8)) := by
    have hh := recovered_close w (x := f a) hv (fun i => hm _)
    obtain ⟨s,hs⟩ := can_decode (f a) (hb a)
    have hd : plane s = recover u (f a) := by rw [plane,hs]
    have ht : finrank ℤ (recover u (f a)) ≤ target n := by
      by_contra! hh'
      rw [← hd] at hh hh'
      exact he s hh' hh
    refine ⟨recover u (f a),?_,small_charge w hh ht⟩
    intro i
    exact (minimum_spec _ (show 0 < level u from Nat.two_pow_pos _)).1
      (subset_span (Set.mem_range_self i) : f a i ∈ span ℤ (Set.range (f a)))
  have hs := encode w.code.parameters hb hf hp
  rw [Fintype.card_fin] at hs
  have hh := (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 10000)).trans w.codes_size
  have hlog : totalLog (Fin (seeds n u) → J) = seeds n u * totalLog J := by
    rw [totalLog,Nat.card_fun,Nat.card_fin,Nat.cast_pow,log_pow,totalLog]
  rw [hlog] at hh
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr w.np
  have ht : (0:ℝ) < seeds n u := by
    by_contra! h
    linarith only [w.seeds_bounds.2,hn,mul_nonpos_of_nonneg_of_nonpos
      (by positivity : 0 ≤ 2*(u:ℝ)^5) h]
  linarith only [hh,mul_pos hn ht,mul_le_mul_of_nonneg_right hz ht.le]

end Bernoulli.Cube
