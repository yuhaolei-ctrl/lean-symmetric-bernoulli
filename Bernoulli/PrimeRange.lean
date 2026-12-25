module

public import Bernoulli.SquareBound
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A range of primes up to an exponential cutoff

All constants in the cutoff are absolute. The shift may vary with
the dimension and the prime.
-/

@[expose] public section

namespace Bernoulli

open Matrix Filter Topology

noncomputable def localScale : ℕ := 10000000000000 + 100 * smoothPower
noncomputable def localBits (n : ℕ) : ℕ := n / localScale
noncomputable def primeLimit (n : ℕ) : ℕ := 2 ^ localBits n

theorem localScale_pos : 0 < localScale := by unfold localScale; omega

theorem localBits_tendsto : Tendsto localBits atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop (b*localScale)] with n hn
  exact (Nat.le_div_iff_mul_le localScale_pos).mpr hn

variable {q p m n l : ℕ}

theorem parameter_field (hq : 65536 ≤ q) (hu : q ≤ 2^l) :
    ∃ m ≤ l, FieldRange q m := by
  have hq' : 2^16 ≤ q := hq
  have hc := Nat.le_log_of_pow_le (by decide : 1 < 2) hq'
  have hd := Nat.log_monotone (b := 2) hu
  rw [Nat.log_pow (by decide)] at hd
  refine ⟨Nat.log 2 q / 4,by omega,by omega,?_,?_⟩
  · exact Nat.pow_le_of_le_log (by omega) (by omega)
  · refine (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le.trans ?_
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem local_bits_room (n : ℕ) :
    10000000000000 * localBits n + 100 * (localBits n * smoothPower) ≤ n := by
  have h := Nat.mul_div_le n localScale
  change localScale * localBits n ≤ n at h
  rwa [localScale,add_mul,mul_assoc,mul_comm smoothPower] at h

theorem seed_room {d : ℕ} (hm : m ≤ 2*d) (hp : 0 < d)
    (he : 10000000000000 * d ≤ n) :
    2 * seedSize (3*m) ≤ (n/5)/128 := by
  unfold seedSize batch
  omega

theorem local_mix (hq : 65536 ≤ q) (hm : m ≤ localBits n) (h : FieldRange q m) :
    MixRange q m (4*localBits n) (n/5) := by
  have he := local_bits_room n
  have hp := h.1
  refine ⟨h,hq,?_,?_,?_⟩
  · exact seed_room (d := localBits n) (by omega) (by omega) (by omega)
  · simp only [add_mul,Nat.mul_assoc]
    omega
  · omega

theorem local_pair (hp : 65536 ≤ p) (hp' : p ≤ primeLimit n)
    (hq : 65536 ≤ q) (hq' : q ≤ primeLimit n) :
    ∃ m l : ℕ, PairRange p q m l (4*localBits n) (n/5) := by
  obtain ⟨m,hm,hpm⟩ := parameter_field hp hp'
  obtain ⟨l,hl,hql⟩ := parameter_field hq hq'
  have he := local_bits_room n
  have hc := hpm.1
  refine ⟨m,l,local_mix hp hm hpm,local_mix hq hl hql,?_,?_⟩
  · exact seed_room (d := localBits n) (by omega) (by omega) (by omega)
  · omega

theorem square_absorb :
    ∀ᶠ n : ℕ in atTop, (9+10*(n:ℝ))*(1/2:ℝ)^(4*localBits n) ≤ (1/2:ℝ)^(2*localBits n) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 1 (r := (1/2:ℝ))
    (by norm_num) (by norm_num)).const_mul (30*(localScale:ℝ))
  rw [mul_zero] at ht
  filter_upwards [localBits_tendsto.eventually (ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))),
    localBits_tendsto.eventually (eventually_ge_atTop 1)] with n he hn
  have h0 := localScale_pos
  have hl : n < (localBits n + 1) * localScale := (Nat.div_lt_iff_lt_mul h0).mp (Nat.lt_succ_self _)
  have hm : 1 ≤ localScale * localBits n := Nat.mul_pos h0 hn
  rw [add_mul,one_mul,mul_comm (localBits n)] at hl
  have hle : localScale ≤ localScale * localBits n := Nat.le_mul_of_pos_right _ hn
  have h1 : 9+10*(n:ℝ) ≤ 30*localScale * (localBits n:ℝ) := by
    exact_mod_cast (by rw [mul_assoc]; omega : 9+10*n ≤ 30*localScale * localBits n)
  change 30*localScale * ((localBits n:ℝ)^1 * (1/2:ℝ)^localBits n) < 1 at he
  rw [pow_one,← mul_assoc] at he
  have h2 : localBits n + 2*localBits n ≤ 4*localBits n := by omega
  refine (mul_le_mul h1 (pow_le_pow_of_le_one (by norm_num) (by norm_num) h2)
    (by positivity) (by positivity)).trans ?_
  rw [pow_add,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) he.le

theorem square_uniform :
    ∀ᶠ n : ℕ in atTop, ∀ q : ℕ, q.Prime → 65536 ≤ q → q ≤ primeLimit n →
      ∀ T : Matrix (Fin (n+1)) (Fin (n+1)) ℤ, Tᵀ = T →
      prob (fun A => (q:ℤ)^2 ∣ (intBits A + T).det) ≤ 4*(1/((q:ℝ)-1))^2 := by
  filter_upwards [square_absorb] with n hn q hq hl hu T hs
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨m,hm,hpm⟩ := parameter_field hl hu
  have hh : PairRange q q m m (4*localBits n) (n/5) := by
    have h := local_mix hl hm hpm
    have he := local_bits_room n
    have hc := hpm.1
    exact ⟨h,h,seed_room (d := localBits n) (by omega) (by omega) (by omega),by omega⟩
  have h1 : (1:ℝ) < q := by exact_mod_cast hq.one_lt
  have h2 : (q:ℝ) ≤ 2^localBits n := by unfold primeLimit at hu; exact_mod_cast hu
  have hp : (1/2:ℝ)^(2*localBits n) ≤ (1/((q:ℝ)-1))^2 := by
    rw [mul_comm 2,pow_mul,one_div_pow]
    exact pow_le_pow_left₀ (by positivity)
      (one_div_le_one_div_of_le (by linarith) (by linarith)) _
  exact (prime_square_divides hh T hs).trans (by linarith only [hn,hp])

end Bernoulli
