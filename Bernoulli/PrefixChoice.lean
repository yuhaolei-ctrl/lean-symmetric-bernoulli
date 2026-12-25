module

public import Bernoulli.GridPrefixes
import Mathlib.Tactic.Positivity

/-!
# Number of choices after a common initial segment
-/

@[expose] public section

namespace Bernoulli.Parity

open Module Submodule

variable {n b k H m K : ℕ} {P : ℝ} {T J : Type} [Finite J] [Nonempty J]
  {x : J → T → Fin n → ℤ}

structure Parameters (n b H m k K : ℕ) : Prop where
  positive : 0 < b
  log_le : 1 ≤ Real.log b
  digits : 2*b*H < 2^m
  bound : b*n*4^(k+1) ≤ K^2

def Cheap (b : ℕ) (j : Fin n) (w : T → Fin n → ℤ) : Prop :=
  preCost b (j.val+1) w - preCost b j.val w < Real.log b

theorem cheap_choices (h : Parameters n b H m k K)
    (hx : ∀ i t a, |x i t a| ≤ (H:ℤ)) (hp : ∀ i, preCost b n (x i) ≤ P)
    (j : Fin n) (he : ∀ i a, truncRows j.val (x i) = truncRows j.val (x a))
    (hc : ∀ i, Cheap b j (x i)) :
    sizeLog (Set.range fun i => colAt (x i) j) ≤ columnBudget n b m k K P := by
  classical
  obtain ⟨a⟩ := (inferInstance : Nonempty J)
  let L := preGrid j.val (x a)
  let U := minimum L (b*b)
  have hu : Cheapest L (b*b) U := minimum_spec _ (Nat.mul_pos h.positive h.positive)
  let w := fun t => (⟨truncRows j.val (x a) t,hu.1 (subset_span ⟨t,rfl⟩)⟩ : U)
  have ht : charge b (minimum L b) ≤ P :=
    (preCost_mono h.positive (x a) j.isLt.le le_rfl).trans (hp a)
  let S := Set.range fun i => colAt (x i) j
  have : Nonempty S := (Set.range_nonempty _).to_subtype
  have hd (z : S) (t : T) : |z.val t| ≤ (H:ℤ) := by
    obtain ⟨i,hi⟩ := z.property
    rw [← hi]
    exact hx i t j
  conv_rhs => rw [← Fintype.card_fin n]
  apply column_budget w h.positive h.log_le hu ht h.digits (by rw [Fintype.card_fin]; exact h.bound)
    (z := fun z : S => z.val) Subtype.val_injective hd
  intro z
  obtain ⟨i,hi⟩ := z.property
  let V := minimum (preGrid (j.val+1) (x i)) b
  have hv : Cheapest (preGrid (j.val+1) (x i)) b V := minimum_spec _ h.positive
  have h1 : L = preGrid j.val (x i) := by unfold L preGrid; rw [he a i]
  have h2 : L ≤ shadow V j := h1.symm ▸ pre_shadow hv.1
  have hl : charge b V - charge b (minimum L b) < Real.log b := by
    rw [h1]
    exact hc i
  obtain ⟨d,f,hp',hb,hf,hg⟩ := column_rule h.positive hu hv.2.1 h2 hl
  refine ⟨d,f,hp',hb,hf,?_⟩
  intro t
  apply hg
  have hm : truncRows (j.val+1) (x i) t ∈ V := hv.1 (subset_span ⟨t,rfl⟩)
  change colAt (x i) j = z.val at hi
  rw [prefix_next,hi,he i a] at hm
  exact hm

theorem basic_choices [Fintype T] (z : J → T → ℤ) (hh : ∀ i t, |z i t| ≤ (H:ℤ)) :
    sizeLog (Set.range z) ≤ Fintype.card T * Real.log (2*(H:ℝ)+1) := by
  have ht (u : Set.range z) (t : T) : |u.val t| ≤ (H:ℤ) := by
    obtain ⟨i,hi⟩ := u.property
    rw [← hi]
    exact hh i t
  have hb := box_count (v := fun u : Set.range z => u.val) ht Subtype.val_injective
  have hp : 0 < (Set.range z).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr (Set.range_nonempty _)
  have he := Real.log_le_log (show (0:ℝ) < (Set.range z).ncard by positivity)
    (Nat.cast_le.mpr hb)
  rw [Nat.cast_pow,Real.log_pow] at he
  push_cast at he
  exact he

end Bernoulli.Parity
