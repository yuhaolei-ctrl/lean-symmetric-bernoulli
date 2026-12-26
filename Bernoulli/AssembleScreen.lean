module

public import Bernoulli.ShiftedTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Constructing all the columns by successive weighted choices
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

open ZMod

variable {J : Finset (Fin n)} {k : ℕ} {A : Sample (Fin n)}

theorem partial_screen (w : Scale n l u) (h : Frame U (rows U)) (hs : Stable v U l u J)
    (ha : ¬BitSingular A) (hv : v ∈ Profile.nullGroup q A) (S : Finset (Fin (slots n l u))) :
    ∃ Y : Fin (slots n l u) → Fin n → ZMod q,
      (∀ d ∈ S, Y d ∈ Profile.nullGroup q A ∧ Narrow U l (Y d)) ∧
      ∀ t ∈ boxT l (slots n l u), (∃ i ∈ S, t i ≠ 0) →
        ‖fan J (mix S Y t)‖ ≤ exp (-(grain n u)) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert d S hd ih =>
    obtain ⟨Y,hy,he⟩ := ih
    obtain ⟨a,ha',hf⟩ := choose_shift w h hs ha hv d (mix S Y)
    let Z := Function.update Y d (a • v)
    have hZ (j) (hj : j ∈ S) : Z j = Y j :=
      Function.update_of_ne (ne_of_mem_of_not_mem hj hd) _ _
    refine ⟨Z,?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [show Z j = a • v from Function.update_self ..]
        refine ⟨?_,ha'⟩
        rw [Profile.mem_nullGroup,Matrix.mulVec_smul,Profile.mem_nullGroup.mp hv,smul_zero]
      rw [hZ j hj]
      exact hy j hj
    intro t ht ht'
    have hm : mix (insert d S) Z t = fun i => t d • (a * v i) + mix S Y t i := by
      ext i
      rw [mix,sum_insert hd,show Z d = a • v from Function.update_self ..]
      congr 1
      exact sum_congr rfl fun j hj => by rw [hZ j hj]
    rw [hm]
    by_cases hp : t d = 0
    · simp only [hp,zero_smul,zero_add]
      obtain ⟨i,hi,hi'⟩ := ht'
      exact he t ht ⟨i,(mem_insert.mp hi).resolve_left (fun h0 => hi' (h0 ▸ hp)),hi'⟩
    exact hf t ht hp

theorem assemble (w : Scale n l u) (ha : ¬BitSingular A)
    (hd : ¬ Profile.Distributed q (height n l u) A) :
    ∃ (s : Seed n u) (J : Finset (Fin n)) (Y : Fin (slots n l u) → Fin n → ZMod q),
      10^10 * (#J:ℝ) ≤ n ∧ Frame (plane s) (rows (plane s)) ∧
      Screen (plane s) l u J Y ∧ ∀ d, Y d ∈ Profile.nullGroup q A := by
  unfold Profile.Distributed at hd
  push Not at hd
  obtain ⟨v,hv,hl,b,hb⟩ := hd
  obtain ⟨s,h⟩ := atomic_plane w hb
  obtain ⟨J,hj,hs⟩ := common_mask w ha hv hl h plane_separated
  have hr := rows_spec w h
  obtain ⟨Y,hy,he⟩ := partial_screen w hr hs ha hv univ
  refine ⟨s,J,Y,hj,hr,⟨fun d => (hy d (mem_univ _)).2,?_⟩,fun d => (hy d (mem_univ _)).1⟩
  intro t ht ht'
  exact he t ht (by simpa [funext_iff] using ht')

end Bernoulli.Cube
