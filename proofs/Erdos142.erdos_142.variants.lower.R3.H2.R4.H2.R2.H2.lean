import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2
import Mathlib

open Filter Real

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R4_H2_R2.H2 := by
  intro C c η hC hc hη
  let L : ℝ := (Real.log 4 + |Real.log C| + 1) / c
  have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hL_pos : 0 < L := div_pos (by positivity) hc
  obtain ⟨K, hK⟩ := exists_nat_gt (L ^ (1 / η))
  refine eventually_atTop.mpr ⟨K + 1, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hKm : L ^ (1 / η) ≤ (m : ℝ) :=
    hK.le.trans (by exact_mod_cast (show K ≤ m by omega))
  have hL_le : L ≤ (m : ℝ) ^ η := by
    have hpow := Real.rpow_le_rpow (by positivity) hKm hη.le
    rwa [← Real.rpow_mul hL_pos.le, one_div_mul_cancel hη.ne', Real.rpow_one] at hpow
  have hcL : Real.log 4 + |Real.log C| + 1 ≤ c * (m : ℝ) ^ η := by
    have h := mul_le_mul_of_nonneg_left hL_le hc.le
    have heq : c * L = Real.log 4 + |Real.log C| + 1 := by
      dsimp [L]
      field_simp [hc.ne']
    linarith
  have hexp_bound : Real.log C + (m : ℝ) * Real.log 4 ≤ c * (m : ℝ) ^ (1 + η) := by
    have hlogC : Real.log C ≤ |Real.log C| * (m : ℝ) := by
      have h1 : Real.log C ≤ |Real.log C| := le_abs_self _
      have h2 : |Real.log C| * 1 ≤ |Real.log C| * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hm1 (abs_nonneg _)
      linarith
    have hrpow : (m : ℝ) ^ (1 + η) = (m : ℝ) * (m : ℝ) ^ η := by
      rw [Real.rpow_add hm_pos, Real.rpow_one]
    rw [hrpow]
    have hmul := mul_le_mul_of_nonneg_right hcL hm_pos.le
    nlinarith
  have hC4 : C * (4 : ℝ) ^ m ≤ Real.exp (c * (m : ℝ) ^ (1 + η)) := by
    have h4 : (4 : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    rw [← Real.exp_log hC, h4, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hexp_bound
  have hpow2 : (2 : ℝ) ^ m * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by
    rw [← mul_pow]
    norm_num
  rw [one_div_pow, le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
  have hexp_pos : 0 < Real.exp (c * (m : ℝ) ^ (1 + η)) := Real.exp_pos _
  rw [show -c * (m : ℝ) ^ (1 + η) = -(c * (m : ℝ) ^ (1 + η)) by ring, Real.exp_neg]
  have hgoal : C * (4 : ℝ) ^ m * (Real.exp (c * (m : ℝ) ^ (1 + η)))⁻¹ ≤ 1 :=
    (mul_inv_le_iff₀ hexp_pos).mpr (by linarith)
  calc (2 : ℝ) ^ m * (C * (Real.exp (c * (m : ℝ) ^ (1 + η)))⁻¹) * (2 : ℝ) ^ m
      = C * ((2 : ℝ) ^ m * (2 : ℝ) ^ m) * (Real.exp (c * (m : ℝ) ^ (1 + η)))⁻¹ := by ring
    _ = C * (4 : ℝ) ^ m * (Real.exp (c * (m : ℝ) ^ (1 + η)))⁻¹ := by rw [hpow2]
    _ ≤ 1 := hgoal
