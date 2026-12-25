module

public import Bernoulli.RichSystem
import Mathlib.Tactic.Ring

/-!
# Subset-sum coincidences of real null vectors

An integral generator stays nonzero over every prime field. All subset-sum
coincidences of a nonzero vector on its real line survive this reduction.
-/

@[expose] public section

namespace Bernoulli

open Finset Matrix Filter

variable {ι : Type} [Fintype ι] {q m : ℕ} [Fact q.Prime] {A : Sample ι} {v : ι → ℤ}

theorem Generator.nonzero_mod (h : Generator A v) (q : ℕ) [Fact q.Prime] :
    (fun i => (v i : ZMod q)) ≠ 0 := by
  intro he
  have hp : q.Prime := Fact.out
  choose w hw using fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd (v i) q).mp (congrFun he i)
  have hv : v = (q:ℤ) • w := funext hw
  have hq : ((q:ℤ):ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm : realVec w ∈ nullSpace A := by
    apply ((nullSpace A).smul_mem_iff hq).mp
    rw [← realVec_smul,← hv]
    exact h.2.1
  obtain ⟨c,hc⟩ := h.2.2 _ hm
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! hh
    exact h.1 (funext hh)
  have he' : (q:ℤ)*c = 1 := by
    apply mul_right_cancel₀ hi
    rw [mul_assoc,one_mul]
    exact (congrFun (congrArg (fun u => (q:ℤ) • u) hc) i).trans (hw i).symm
  have hd : (q : ℤ) ∣ (1:ℤ) := ⟨c,he'.symm⟩
  exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 1) hp.one_lt
    (Int.ofNat_dvd.mp (by simpa using hd))

omit [Fintype ι] in
theorem walk_mod (v : ι → ℤ) (S : Finset ι) (x : ι → Bool) :
    walk (fun i => (v i : ZMod q)) S x = ((walk v S x : ℤ) : ZMod q) := by
  rw [walk,walk,Int.cast_sum]
  exact sum_congr rfl fun i _ => by cases x i <;> simp

theorem Generator.mod_null (h : Generator A v) :
    binary (ZMod q) A *ᵥ (fun i => (v i : ZMod q)) = 0 := by
  funext i
  rw [binary_mulVec,walk_mod,(int_mem_nullSpace_iff v A).mp h.2.1 i]
  simp

omit [Fintype ι] in
theorem walk_multiple (v : ι → ℤ) (c : ℝ) (S : Finset ι) (x : ι → Bool) :
    walk (c • realVec v) S x = c * ((walk v S x : ℤ) : ℝ) := by
  rw [walk,walk,Int.cast_sum,mul_sum]
  exact sum_congr rfl fun i _ => by cases x i <;> simp [realVec]

variable [DecidableEq ι]

theorem Generator.collision_le_mod (h : Generator A v) (hc : corank A = 1)
    {u : ι → ℝ} (hu : u ∈ nullSpace A) (hn : u ≠ 0) :
    collision (walk u univ) ≤ collision (walk (fun i => (v i : ZMod q)) univ) := by
  obtain ⟨a,rfl⟩ := kernel_multiple hc h.2.1 (realVec_ne_zero h.1) hu
  have ha : a ≠ 0 := fun he => hn (by rw [he,zero_smul])
  apply prob_mono
  rintro ⟨x,y⟩ he
  simp only [walk_multiple,mul_right_inj' ha,Int.cast_inj] at he
  simp only [walk_mod,he]

theorem real_rich_bound {n : ℕ} (h : FieldRange q m) (hn : 2 * seedSize m ≤ (n+1) / 128) :
    prob (fun A : Sample (Fin (n+1)) => ¬TrivialRows A ∧ corank A = 1 ∧
      ∃ u : Fin (n+1) → ℝ, u ∈ nullSpace A ∧ u ≠ 0 ∧
        (1/2:ℝ)^(2*m) ≤ collision (walk u univ)) ≤
        (9/20:ℝ)^(n+1) + (1/4:ℝ)^(n+1) := by
  have h0 := rich_null_bound (ι := Fin (n+1)) h (by simpa using hn)
  rw [Fintype.card_fin] at h0
  refine le_trans ?_ h0
  apply prob_mono
  rintro A ⟨ht,hc,u,hu,hu',hr⟩
  obtain ⟨v,_,hv,_⟩ := integral_adjugate hc
  exact ⟨ht,_,hv.nonzero_mod q,hr.trans (hv.collision_le_mod hc hu hu'),
    by rw [add_zero]; exact hv.mod_null⟩

end Bernoulli
