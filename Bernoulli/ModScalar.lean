module

public import Bernoulli.ModCharge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One and three bit tests in odd characteristic
-/

@[expose] public section

namespace Bernoulli

open Finset

variable {K ι : Type} [Field K]

theorem pick_injective {a : K} (ha : a ≠ 0) : Function.Injective (pick a) := by
  rintro (_|_) (_|_) <;> simp [ha,Ne.symm ha]

def tripleHit (a b c t : K) (x : Triple) : Prop :=
  pick a x.1 + pick b x.2.1 + pick c x.2.2 = t

theorem triple_impossible (h2 : (2:K) ≠ 0) {a b c t : K} (hb : b ≠ 0) (hc : c ≠ 0)
    (x y z w : Bool) (hx : pick a x = t) (hy : pick a y + b = t)
    (hz : pick a z + c = t) (hw : pick a w + b + c = t) : False := by
  have cancel {u v : K} (h : u + v = u) : v = 0 := add_left_cancel (h.trans (add_zero _).symm)
  have hxy : x ≠ y := by
    rintro rfl
    rw [hx] at hy
    exact hb (cancel hy)
  have hxz : x ≠ z := by
    rintro rfl
    rw [hx] at hz
    exact hc (cancel hz)
  have hyw : y ≠ w := by
    rintro rfl
    rw [hy] at hw
    exact hc (cancel hw)
  have he : y = z ∧ w = x := by
    revert hxy hxz hyw
    cases x <;> cases y <;> cases z <;> cases w <;> simp
  rw [← he.1] at hz
  have hbc := add_left_cancel (hy.trans hz.symm)
  rw [he.2,hx,← hbc,add_assoc] at hw
  have hh : b+b = 0 := cancel hw
  exact (mul_ne_zero h2 hb) (by rwa [two_mul])

theorem prob_triple_hit (h2 : (2:K) ≠ 0) {a b c : K} (ha : a ≠ 0)
    (hb : b ≠ 0) (hc : c ≠ 0) (t : K) :
    prob (tripleHit a b c t) ≤ 3/8 := by
  classical
  let f : {x // tripleHit a b c t x} → Bool × Bool := fun x => x.val.2
  have hi : Function.Injective f := by
    rintro ⟨⟨u,x⟩,h⟩ ⟨⟨v,y⟩,g⟩ he
    change x = y at he
    subst y
    have huv : u = v := pick_injective ha (add_right_cancel (add_right_cancel (h.trans g.symm)))
    subst v
    rfl
  have hn : ¬ Function.Surjective f := by
    intro h
    have choose (p : Bool × Bool) : ∃ x : Bool, tripleHit a b c t (x,p) := by
      obtain ⟨⟨⟨x,y⟩,hy⟩,he⟩ := h p
      change y = p at he
      subst y
      exact ⟨x,hy⟩
    obtain ⟨x,hx⟩ := choose (false,false)
    obtain ⟨y,hy⟩ := choose (true,false)
    obtain ⟨z,hz⟩ := choose (false,true)
    obtain ⟨w,hw⟩ := choose (true,true)
    simp only [tripleHit,pick_false,pick_true,add_zero] at hx hy hz hw
    exact triple_impossible h2 hb hc x y z w hx hy hz hw
  have hh := Fintype.card_lt_of_injective_not_surjective f hi hn
  have h : Nat.card {x // tripleHit a b c t x} ≤ 3 := by
    rw [Nat.card_eq_fintype_card]
    exact Nat.le_of_lt_succ (by simpa using hh)
  have hn' : (Nat.card {x // tripleHit a b c t x}:ℝ) ≤ 3 := by exact_mod_cast h
  rw [prob,show Nat.card Triple = 8 by simp [Triple],Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right hn' (by norm_num)

variable [Fintype ι] [DecidableEq ι]

/-- A new bit can be exposed even when the trial function was already
defined on the whole cube. -/
theorem expose_word {Ω : Type} [Fintype Ω] [Nonempty Ω] (f : Ω → ι → Bool)
    (P : (ι → Bool) → Prop) (c : ℝ)
    (h : ∀ x, prob (fun t => P (xorWord (f t) x)) ≤ c) : prob P ≤ c :=
  prob_randomize_le P (fun t => xorWord (f t)) c h

theorem walk_atom_half {S : Finset ι} {v : ι → K} {i : ι} (hi : i ∈ S)
    (hv : v i ≠ 0) (t : K) : atom (walk v S) t ≤ 1/2 := by
  classical
  let f := fun (b : Bool) (j : ι) => if j = i then b else false
  apply expose_word f
  intro x
  let P := fun b => walk v S (xorWord (f b) x) = t
  have he (b) : walk v S (xorWord (f b) x) =
      pick (v i) (x i ^^ b) + walk v (S.erase i) x := by
    unfold walk
    rw [← add_sum_erase _ _ hi]
    apply congrArg₂ (· + ·)
    · simp [xorWord,f]
    · apply sum_congr rfl
      intro j hj
      simp [xorWord,f,(mem_erase.mp hj).1]
  have hh : Nat.card (Subtype P) ≤ 1 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_le_one_iff]
    rintro ⟨b,hb⟩ ⟨c,hc⟩
    have hbc := hb.trans hc.symm
    rw [he,he] at hbc
    have h' := pick_injective hv (add_right_cancel hbc)
    exact Subtype.ext (by simpa using h')
  change prob P ≤ _
  rw [prob,show Nat.card Bool = 2 by simp,Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hh) (by norm_num)

theorem walk_atom_three (h2 : (2:K) ≠ 0) {S : Finset ι} {v : ι → K}
    (hs : 2 < #S) (hv : ∀ i ∈ S, v i ≠ 0) (t : K) : atom (walk v S) t ≤ 3/8 := by
  obtain ⟨a,ha,b,hb,c,hc,hab,hac,hbc⟩ := two_lt_card.mp hs
  let f := fun (p : Triple) (i : ι) => if i = a then p.1 else if i = b then p.2.1
    else if i = c then p.2.2 else false
  apply expose_word f
  intro x
  let e := shiftTriple (x a,x b,x c)
  let D : Finset ι := {a,b,c}
  have hd : D ⊆ S := by simp [D,insert_subset_iff,ha,hb,hc]
  let P := tripleHit (v a) (v b) (v c) (t - walk v (S \ D) x)
  have he : prob (fun p => P (e p)) = prob P := prob_equiv e (fun _ => Iff.rfl)
  refine le_trans ?_ (he.le.trans (prob_triple_hit h2 (hv _ ha) (hv _ hb) (hv _ hc) _))
  apply prob_mono
  intro p hp
  change walk v S (xorWord (f p) x) = t at hp
  have he' : walk v (S \ D) (xorWord (f p) x) = walk v (S \ D) x := by
    apply walk_bits
    intro j hj
    have h := (mem_sdiff.mp hj).2
    simp only [D,mem_insert,mem_singleton,not_or] at h
    simp [xorWord,f,h.1,h.2.1,h.2.2]
  have hsplit : walk v (S \ D) (xorWord (f p) x) + walk v D (xorWord (f p) x) = t := by
    unfold walk at *
    rwa [sum_sdiff hd]
  rw [he',add_comm,← eq_sub_iff_add_eq] at hsplit
  change pick (v a) (p.1 ^^ x a) + pick (v b) (p.2.1 ^^ x b) +
    pick (v c) (p.2.2 ^^ x c) = _
  simpa [D,walk,hab,hac,hbc,hab.symm,hac.symm,hbc.symm,
    xorWord,f,Bool.xor_comm,add_assoc] using hsplit

end Bernoulli
