module

public import Bernoulli.ProbeRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Independent row costs at fixed rounded labels
-/

@[expose] public section

namespace Bernoulli.Cube

open Finset Real Parity

open Module Submodule

variable {n l u : ℕ} {U V : Parity.Grid (Fin n)}
variable {q : ℕ} [NeZero q] {v : Fin n → ZMod q}

open ZMod

variable {J : Finset (Fin n)} {k : ℕ} {A : Sample (Fin n)}

theorem near_prob (w : Scale n l u) {Y : Fin (slots n l u) → Fin n → ZMod q}
    (h : Screen U l u J Y) :
    prob (Near l Y) ≤ (8 / (Freq l:ℝ)^(slots n l u))^#(Jᶜ) := by
  apply prob_randomize_le _ (flipBlock Jᶜ J ∅)
  intro B
  let z := fun (i : ↥(Jᶜ)) d => walk (Y d) (univ \ (J ∪ ∅)) (row i.val B)
  let P := fun (i : ↥(Jᶜ)) (p : WordPair (Fin n)) =>
    ∀ d, gap (shifted Y J (z i) p.1 d) ≤ width n l
  have hp (i : ↥(Jᶜ)) (_ : i ∈ univ) : prob (P i) ≤ 8 / (Freq l:ℝ)^(slots n l u) :=
    (prob_fst (Ω' := Fin n → Bool) (fun b => ∀ d, gap (shifted Y J (z i) b d) ≤ width n l)).le.trans
      (row_prob w h (z i))
  calc
    _ ≤ prob (fun t => ∀ i, P i (shiftRows Jᶜ B t i)) := by
      apply prob_mono
      intro t ht i d
      have he := ht i.val d
      rw [flipBlock_walk (I := J) (J := ∅) (by simp) (by rw [union_empty]; exact disjoint_compl_left) (Y d) B t i] at he
      simpa only [shifted,z,walk,sum_empty,add_zero] using he
    _ = prob (fun p : ↥(Jᶜ) → WordPair (Fin n) => ∀ i, P i (p i)) :=
      prob_equiv (shiftRows Jᶜ B) (fun _ => Iff.rfl)
    _ ≤ _ := by
      rw [prob_pi P]
      simpa only [prod_const,card_univ,Fintype.card_coe] using
        prod_le_prod₀ (s := (univ : Finset ↥(Jᶜ))) (fun i _ => prob_nonneg (P i)) hp

def Matches (q : ℕ) [NeZero q] (U : Parity.Grid (Fin n)) (u : ℕ) (J : Finset (Fin n))
    (c : Fin k → Label n l) (B : Sample (Fin n)) : Prop :=
  ∃ Y : Fin k → Fin n → ZMod q, Screen U l u J Y ∧
    (∀ d, label l (Y d) = c d) ∧ ∀ d, Y d ∈ Profile.nullGroup q B

theorem matches_prob (w : Scale n l u) (q : ℕ) [NeZero q] (U : Parity.Grid (Fin n))
    (J : Finset (Fin n)) (c : Fin (slots n l u) → Label n l) :
    prob (Matches q U u J c) ≤ (8 / (Freq l:ℝ)^(slots n l u))^#(Jᶜ) := by
  by_cases he : ∃ A, Matches q U u J c A
  · obtain ⟨B,Y,h,hy,_⟩ := he
    refine le_trans (prob_mono ?_) (near_prob w h)
    rintro A ⟨Z,_,hz,hz'⟩
    exact near_of_label (fun d => (hy d).trans (hz d).symm) hz'
  have hz : ∀ B, ¬ Matches q U u J c B := not_exists.mp he
  simp only [prob_eq_mean,ind_of_false (hz _),mean_const]
  positivity

def Found (q : ℕ) [NeZero q] (U : Parity.Grid (Fin n)) (l u : ℕ) (J : Finset (Fin n))
    (A : Sample (Fin n)) :=
  10^10 * (#J:ℝ) ≤ n ∧ Frame U (rows U) ∧
    ∃ Y : Fin (slots n l u) → Fin n → ZMod q, Screen U l u J Y ∧
      ∀ d, Y d ∈ Profile.nullGroup q A

theorem found_labels (h : Found q U l u J A) :
    ∃ c ∈ Fintype.piFinset (fun _ : Fin (slots n l u) => net U l), Matches q U u J c A := by
  obtain ⟨_,hf,Y,hy,he⟩ := h
  exact ⟨fun d => label l (Y d),Fintype.mem_piFinset.mpr fun d =>
    mem_filter.mpr ⟨mem_univ _,reported hf (hy.1 d)⟩,Y,hy,fun _ => rfl,he⟩

end Bernoulli.Cube
