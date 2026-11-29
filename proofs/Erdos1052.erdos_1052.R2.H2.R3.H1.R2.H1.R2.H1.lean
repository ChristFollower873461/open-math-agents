import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2
import Mathlib

/-!
# Mersenne Residue Locking and Quadratic-Reciprocity Seed Exclusions

Proves hypothesis `H1` of reduction `Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R2`
(by @keiichisince1986-bot).
-/

namespace OMA.P_Erdos1052_R2_MersenneUnaryQR

open OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2 (pow_two_even_mod_three)

private lemma mersenne_residues {q : ℕ} (hq : q.Prime) (hq3 : 3 < q)
    (hord : ordCompl[2] (1 + q) = 1) : q % 8 = 7 ∧ q % 3 = 1 := by
  let k := (1 + q).factorization 2
  have hproj : 2 ^ k = 1 + q := by
    have h1 := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    change 2 ^ k * ordCompl[2] (1 + q) = 1 + q at h1
    rwa [hord, mul_one] at h1
  have hk3 : 3 ≤ k := by
    by_contra hk
    interval_cases k <;> omega
  obtain ⟨m, hm⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have h8 : 8 ∣ 1 + q := by
    refine ⟨2 ^ m, ?_⟩
    rw [← hproj, hm, pow_add]
    ring
  have hq8 : q % 8 = 7 := by
    obtain ⟨t, ht⟩ := h8
    omega
  have hq3_ne0 : q % 3 ≠ 0 := by
    intro h0
    have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
    have heq := (hq.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd
    omega
  have hk_odd : k % 2 = 1 := by
    by_contra hke
    have hk0 : k = 2 * (k / 2) := by omega
    have hm3 : (2 ^ k) % 3 = 1 := by
      rw [hk0]
      exact pow_two_even_mod_three (k / 2)
    rw [hproj] at hm3
    omega
  have hm3 : (2 ^ k) % 3 = 2 := by
    rw [show k = 2 * (k / 2) + 1 by omega, pow_succ, Nat.mul_mod, pow_two_even_mod_three]
  rw [hproj] at hm3
  exact ⟨hq8, by omega⟩

private lemma not_dvd_seed_of_eight_dvd_shift {p a : ℕ} (hp : p.Prime)
    (h8 : 8 ∣ 1 + p) : ¬ p ∣ 2 ^ a + 1 := by
  intro hd
  obtain ⟨m, hm⟩ := h8
  have hp8 : p % 8 = 7 := by omega
  have : Fact p.Prime := ⟨hp⟩
  have hsq := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).2 (Or.inr hp8)
  have hz : (2 : ZMod p) ^ a + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ p).2 hd
  have he : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have h4 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).1 (he ▸ hsq.pow a)
  omega

theorem step_proof : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2.H1 := by
  refine ⟨fun q hq hq3 hord => mersenne_residues hq hq3 hord,
    fun p a hp h8 => not_dvd_seed_of_eight_dvd_shift hp h8, ?_⟩
  intro p q a hp hq hq3 hord hpq
  obtain ⟨hq8, hq_mod3⟩ := mersenne_residues hq hq3 hord
  have hp8 : p % 8 = 5 := by omega
  have hp3 : p % 3 = 1 := by omega
  refine ⟨hp8, hp3, ?_⟩
  intro hd
  by_contra hne
  obtain ⟨u, rfl⟩ := Nat.not_even_iff_odd.mp hne
  have : Fact p.Prime := ⟨hp⟩
  have hz : (2 : ZMod p) ^ (2 * u + 1) + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ p).2 hd
  have he : (2 : ZMod p) ^ (2 * u + 1) = -1 := eq_neg_of_add_eq_zero_left hz
  have hm2 : IsSquare (-2 : ZMod p) := by
    refine ⟨(2 : ZMod p) ^ (u + 1), ?_⟩
    rw [← pow_add, show (u + 1) + (u + 1) = (2 * u + 1) + 1 by omega, pow_succ, he]
    ring
  have hi : IsSquare (-1 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_one_iff (p := p)).2 (by omega)
  have h2sq : IsSquare (2 : ZMod p) := by
    simpa using hm2.mul hi
  have h8 := (ZMod.exists_sq_eq_two_iff (p := p) (by omega)).1 h2sq
  omega

end OMA.P_Erdos1052_R2_MersenneUnaryQR

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R2.H1 :=
  OMA.P_Erdos1052_R2_MersenneUnaryQR.step_proof
