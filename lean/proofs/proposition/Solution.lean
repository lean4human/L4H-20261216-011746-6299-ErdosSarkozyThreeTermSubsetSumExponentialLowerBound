import Target
import E817.QualitativeBound

/-
Disproof using Simone Costa's qualitative bound from A negative answer to the
Erdős–Sárközy question, including the empty sum in the admissibility criterion.
https://doi.org/10.5281/zenodo.22638810
CC BY 4.0, https://creativecommons.org/licenses/by/4.0/
This file adds the bridge to the frozen threshold and its explicit lower bound.
-/

open Filter ErdosSarkozy817

private theorem threshold_eq_costa_g3 (n : ℕ) : erdosSarkozyThreeAPThreshold n = g3 n := by
  classical
  let endpoints : Set ℕ := {N | G3Witness n N}
  change sInf endpoints = g3 n
  have hwitness : g3 n ∈ endpoints := by
    change G3Witness n (g3 n)
    unfold g3
    exact Nat.find_spec (exists_g3Witness n)
  have hmin : g3 n ≤ sInf endpoints := by
    apply le_csInf ⟨g3 n, hwitness⟩
    intro N hN
    change G3Witness n N at hN
    exact g3_le_of_witness hN
  exact le_antisymm (Nat.sInf_le hwitness) hmin

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  unfold wishpool_target_prop
  rintro ⟨c, hc, n₀, _, hLower⟩
  have hε : 0 < c / 2 := by positivity
  obtain ⟨d, hd, hUpper⟩ := theorem1_1 hε
  obtain ⟨L, hL⟩ := eventually_atTop.mp hUpper
  let ℓ := max L n₀
  have hn : n₀ ≤ d * ℓ := by
    calc
      n₀ ≤ ℓ := le_max_right L n₀
      _ ≤ d * ℓ := by
        simpa only [one_mul] using Nat.mul_le_mul_right ℓ (show 1 ≤ d by omega)
  have hupper := hL ℓ (le_max_left L n₀)
  have hlower := hLower (d * ℓ) hn
  rw [threshold_eq_costa_g3] at hlower
  have hpow : 0 < (3 : ℝ) ^ (d * ℓ) := by positivity
  have hhalf : c / 2 < c := by linarith
  exact (not_lt_of_ge (hlower.trans hupper)) (mul_lt_mul_of_pos_right hhalf hpow)
