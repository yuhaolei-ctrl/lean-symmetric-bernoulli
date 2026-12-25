module

public import Bernoulli.PairClear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Labels for the inverse pairing on a sublattice

The first label selects a coset of the cyclic subgroup. On each
coset a second label, a single residue, suffices to recover every
pairing modulo one with a vector in the sublattice.
-/

@[expose] public section

namespace Bernoulli

open Matrix Module Submodule Parity

variable {I J : Type} [Fintype I] [DecidableEq I]
  {B : Sample I} {v x y z : I → ℤ} {d : ℕ} {L : Parity.Grid I}

theorem cleared_difference (hB : ¬BitSingular B) (hc : Cleared B d L) (hz : z ∈ L)
    {a b : ℤ} (hab : (a:ZMod d) = b) (hx : x - a • z ∈ imageGrid B)
    (hy : y - b • z ∈ imageGrid B) (w : I → ℤ) (hw : w ∈ L) :
    Whole (dualPair B (x-y) w) := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a-b) d).mp
    (by rw [Int.cast_sub,hab,sub_self])
  have hh : x-y-(a-b) • z ∈ imageGrid B := by
    rw [sub_smul,sub_sub_sub_comm]
    exact (imageGrid B).sub_mem hx hy
  have he := image_whole hB hh w
  rw [dual_sub,dual_smul,hk,Int.cast_mul,Int.cast_natCast,mul_comm (d:ℝ),mul_assoc] at he
  exact he.shift.mpr ((hc _ hz w hw).scale k)

theorem labels (hB : ¬BitSingular B) (v : I → ℤ) (hc : Cleared B d L)
    (X : J → I → ℤ) (hx : ∀ i, X i ∈ L) :
    ∃ f : J → ((I → ℤ) ⧸ plusOne B v) × ZMod d,
      ∀ i j, f i = f j → ∀ w ∈ L, Whole (dualPair B (X i - X j) w) := by
  let M := plusOne B v
  let g := fun i => M.mkQ (X i)
  obtain ⟨z,hz,hs⟩ := subcyclic B v L
  choose a ha using fun q : Set.range g => q.property
  let q := Set.rangeFactorization g
  have hp (i : J) : X i - X (a (q i)) ∈ M :=
    (Submodule.Quotient.eq M).mp (ha (q i)).symm
  choose k hk using fun i => hs (X i - X (a (q i))) (L.sub_mem (hx _) (hx _)) (hp i)
  refine ⟨fun i => (g i,(k i:ZMod d)),?_⟩
  intro i j hij w hw
  have he : q i = q j := Subtype.ext (congrArg Prod.fst hij)
  have ht := cleared_difference hB hc hz (a := k i) (b := k j) (congrArg Prod.snd hij)
    (hk i) (hk j) w hw
  rwa [he,sub_sub_sub_cancel_right] at ht

noncomputable def logIndex (B : Sample I) (v : I → ℤ) := Real.log (cyclicIndex B v:ℝ)

theorem integral_slice [Finite J] [Nonempty J] (hB : ¬BitSingular B) (v : I → ℤ)
    (hc : Cleared B (cyclicIndex B v ^ 2) L) (X : J → I → ℤ) (hx : ∀ i, X i ∈ L) :
    ∃ S : Set J, S.Nonempty ∧ totalLog J ≤ sizeLog S + 3*logIndex B v ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ w ∈ L, Whole (dualPair B (X i - X j) w) := by
  let g := cyclicIndex B v
  let Y := (I → ℤ) ⧸ plusOne B v
  have hy : Finite Y := Nat.finite_of_card_ne_zero (cyclic_pos hB v).ne'
  have hg : 0 < g := cyclic_pos hB v
  have : NeZero (g^2) := ⟨(pow_pos hg _).ne'⟩
  obtain ⟨f,he⟩ := labels hB v hc X hx
  obtain ⟨S,hs,hf,hl⟩ := log_fiber f
  have hm := sizeLog_mono (Set.range_nonempty f) (Set.subset_univ _)
  have hh : sizeLog (Set.univ : Set (Y × ZMod (g^2))) = 3 * logIndex B v := by
    rw [sizeLog,Set.ncard_univ,Nat.card_prod,Nat.card_eq_fintype_card (α := ZMod (g^2)),ZMod.card]
    change Real.log (((g*g^2:ℕ):ℝ)) = 3 * Real.log (g:ℝ)
    rw [← pow_succ',Nat.cast_pow,Real.log_pow]
    norm_num
  exact ⟨S,hs,hl.trans (add_le_add le_rfl (hm.trans_eq hh)),
    fun i hi j hj => he i j (hf i hi j hj)⟩

end Bernoulli
