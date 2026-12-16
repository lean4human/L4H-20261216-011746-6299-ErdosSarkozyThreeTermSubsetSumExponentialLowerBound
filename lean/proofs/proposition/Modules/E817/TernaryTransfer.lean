import E817.Lattice

/-
Adapted for Lean4Human 6299 from Simone Costa, A negative answer to the
Erdős–Sárközy question, Lean certificate deposited at Zenodo.
https://doi.org/10.5281/zenodo.22638810
Costa's material is credited under CC BY 4.0.
https://creativecommons.org/licenses/by/4.0/

Astra material from tadamcz/erdos1, Erdos1/Resolutions/Erdos1_219usd_38h.lean.
Copyright 2026 Tom Adamczewski / Epoch AI.
The Lean proofs were produced by GPT-6 Astra (OpenAI).
https://github.com/tadamcz/erdos1
Licensed under Apache License 2.0. A copy is in the repository's LICENSE.
https://www.apache.org/licenses/LICENSE-2.0

Changes for this adaptation include splitting the source into modules,
selecting the dependencies of the qualitative bound, and expanding
several interfaces explicitly for the frozen environment.
-/

open Filter
open scoped BigOperators Topology Real

namespace ErdosSarkozy817

open ErdosCounter
open Matrix Finset

/-- Integral scaling just above the desired ternary scale and the fixed perturbation buffer. -/
noncomputable def ternaryScale (D : ℕ) (K : ℝ) (ℓ : ℕ) : ℤ :=
  (⌈((3 : ℝ) ^ ℓ + K) / (D : ℝ)⌉₊ : ℤ)

theorem ternaryScale_nonneg (D : ℕ) (K : ℝ) (ℓ : ℕ) :
    0 ≤ ternaryScale D K ℓ := by
  simp [ternaryScale]

/-- Rounding preserves the required additive buffer at ternary scale. -/
theorem ternaryScale_buffer {D : ℕ} (hD : 0 < D) (K : ℝ) (ℓ : ℕ) :
    (3 : ℝ) ^ ℓ + K ≤ (D : ℝ) * (ternaryScale D K ℓ : ℝ) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have h := Nat.le_ceil (((3 : ℝ) ^ ℓ + K) / (D : ℝ))
  have h' := (div_le_iff₀ hD').mp h
  simpa [ternaryScale, mul_comm] using h'

/-- The ternary scaling parameter is asymptotic to `3^ℓ / D`. -/
theorem ternaryScale_limit {D : ℕ} (hD : 0 < D) {K : ℝ} (hK : 0 ≤ K) :
    Tendsto (fun ℓ => (ternaryScale D K ℓ : ℝ) / (3 : ℝ) ^ ℓ)
      atTop (𝓝 (1 / (D : ℝ))) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hpow : Tendsto (fun ℓ : ℕ => (3 : ℝ) ^ ℓ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hu : Tendsto
      (fun ℓ : ℕ => 1 / (D : ℝ) + (K / (D : ℝ) + 1) / (3 : ℝ) ^ ℓ)
      atTop (𝓝 (1 / (D : ℝ))) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hpow)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
  · intro ℓ
    have hp : (0 : ℝ) < 3 ^ ℓ := by positivity
    have hb := ternaryScale_buffer hD K ℓ
    apply (le_div_iff₀ hp).mpr
    have hh : (3 : ℝ) ^ ℓ / D ≤ (ternaryScale D K ℓ : ℝ) :=
      (div_le_iff₀ hD').mpr (by nlinarith)
    simpa [div_eq_mul_inv, mul_comm] using hh
  · intro ℓ
    have hp : (0 : ℝ) < 3 ^ ℓ := by positivity
    have hc := Nat.ceil_lt_add_one
      (show (0 : ℝ) ≤ (3 ^ ℓ + K) / D by positivity)
    have hceil : (ternaryScale D K ℓ : ℝ) < (3 ^ ℓ + K) / D + 1 := by
      simpa [ternaryScale] using hc
    apply (div_le_iff₀ hp).mpr
    have he : (1 / (D : ℝ) + (K / (D : ℝ) + 1) / 3 ^ ℓ) * 3 ^ ℓ =
        (3 ^ ℓ + K) / D + 1 := by
      field_simp
      ring
    rw [he]
    exact hceil.le

/-- Lower powers of a scale asymptotic to `l * 3^ℓ` disappear after normalization. -/
theorem ternaryScale_lower_power_limit (t : ℕ → ℤ) (l : ℝ)
    (ht : Tendsto (fun ℓ => (t ℓ : ℝ) / (3 : ℝ) ^ ℓ) atTop (𝓝 l))
    {p n : ℕ} (hpn : p < n) :
    Tendsto (fun ℓ => (t ℓ : ℝ) ^ p / ((3 : ℝ) ^ ℓ) ^ n)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun ℓ : ℕ => (3 : ℝ) ^ ℓ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hz := (tendsto_pow_div_pow_atTop_zero (𝕜 := ℝ) hpn).comp hpow
  have hh := (ht.pow p).mul hz
  simp only [mul_zero] at hh
  convert hh using 1
  funext ℓ
  dsimp
  rw [div_pow]
  field_simp

/-- The Astra transfer weights have the same leading coefficient at ternary scale. -/
theorem transferWeights_limit_three {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (s : Fin n → ℤ) (t : ℕ → ℤ) (l : ℝ)
    (ht : Tendsto (fun ℓ => (t ℓ : ℝ) / (3 : ℝ) ^ ℓ) atTop (𝓝 l))
    (i : Fin (n + 1)) :
    Tendsto
      (fun ℓ => (transferWeights U s (t ℓ) i : ℝ) / ((3 : ℝ) ^ ℓ) ^ n)
      atTop (𝓝 (l ^ n * (∏ j, s j : ℤ))) := by
  have hlast : Tendsto
      (fun ℓ => (chainWeights n (fun j => t ℓ * s j) (Fin.last n) : ℝ) /
        ((3 : ℝ) ^ ℓ) ^ n) atTop (𝓝 (l ^ n * (∏ j, s j : ℤ))) := by
    convert (ht.pow n).mul_const ((∏ j, s j : ℤ) : ℝ) using 1
    funext ℓ
    rw [chainWeights_scale, chainWeights_last]
    simp only [Int.cast_mul, Int.cast_pow, Fin.val_last, div_pow]
    ring
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa only [transferWeights_last] using hlast
  · have hlow (j : Fin n) : Tendsto
        (fun ℓ => (U j i : ℝ) *
          (chainWeights n (fun j => t ℓ * s j) j.castSucc : ℝ) /
            ((3 : ℝ) ^ ℓ) ^ n)
        atTop (𝓝 0) := by
      have h := (ternaryScale_lower_power_limit t l ht j.isLt).const_mul
        ((U j i : ℝ) * (chainWeights n s j.castSucc : ℝ))
      simp only [mul_zero] at h
      convert h using 1
      funext ℓ
      rw [chainWeights_scale]
      simp only [Int.cast_mul, Int.cast_pow, Fin.val_castSucc]
      ring
    have hsum := tendsto_finset_sum Finset.univ (fun j _ => hlow j)
    have htot := hsum.add hlast
    simp only [Finset.sum_const_zero, zero_add] at htot
    convert htot using 1
    funext ℓ
    rw [transferWeights_castSucc]
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, add_div, Finset.sum_div]

/-- Ternary version of the integer transfer family proved by the Astra machinery. -/
theorem exists_integer_ternary_transfer_family {r : ℕ}
    (B : Matrix (Fin r) (Fin r) ℚ)
    (hB : B.det ≠ 0) (hadm : CubeAdmissible B) :
    ∃ a : ℕ → Fin (r + 1) → ℤ,
      (∀ ℓ, IntegerRelationFree (a ℓ) (3 ^ ℓ)) ∧
      ∀ i, Tendsto (fun ℓ => (a ℓ i : ℝ) / ((3 : ℝ) ^ ℓ) ^ r)
        atTop (𝓝 |(B.det : ℝ)|) := by
  classical
  obtain ⟨D, A, hD, hA⟩ := rational_matrix_integer_multiple B
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hAD := rational_integer_multiple_det hA
  have hA0 : A.det ≠ 0 := by
    have h : (A.det : ℚ) ≠ 0 := by
      rw [hAD]
      exact mul_ne_zero (pow_ne_zero _ hDq) hB
    exact_mod_cast h
  obtain ⟨P, W, s, hP, hW, hs, hdiag⟩ := integer_positive_diagonalization A hA0
  let U := P⁻¹
  have hPU : P * U = 1 := Matrix.mul_nonsing_inv P hP
  let F := B.map (fun q => (q : ℝ)) * W.map (Int.castRingHom ℝ)
  let E := (snfUnshear P * chainShift r).map (Int.castRingHom ℝ)
  have hF : F.det ≠ 0 := by
    dsimp [F]
    rw [Matrix.det_mul, ← Rat.cast_det, ← Int.cast_det]
    apply mul_ne_zero
    · exact_mod_cast hB
    · exact_mod_cast hW.ne_zero
  have hadmF : ∀ z : Fin r → ℤ,
      ‖zeroSumLift F *ᵥ (fun i => (z i : ℝ))‖ < 1 → z = 0 :=
    cubeAdmissible_integral_basis hadm W hW
  obtain ⟨K, hK0, hK⟩ := exists_perturbation_buffer F hF E
  let t := ternaryScale D K
  let a : ℕ → Fin (r + 1) → ℤ := fun ℓ => transferWeights U s (t ℓ)
  have hmapA : A.map (Int.castRingHom ℝ) = (D : ℝ) • B.map (fun q => (q : ℝ)) := by
    ext i j
    change (A i j : ℝ) = (D : ℝ) * (B i j : ℝ)
    exact_mod_cast hA i j
  have hmapAW : (A * W).map (Int.castRingHom ℝ) = (D : ℝ) • F := by
    rw [Matrix.map_mul, hmapA, Matrix.smul_mul]
  have hmapLift : (zeroSumLift (A * W)).map (Int.castRingHom ℝ) =
      (D : ℝ) • zeroSumLift F := by
    rw [zeroSumLift_map, hmapAW, zeroSumLift_smul]
  have hlead : (1 / (D : ℝ)) ^ r * (∏ i, s i : ℤ) = |(B.det : ℝ)| := by
    have hsprod : (0 : ℤ) < ∏ i, s i := Finset.prod_pos (fun i _ => hs i)
    have habs : (∏ i, s i : ℤ) = |A.det| := by
      simpa [abs_of_pos hsprod] using diagonalization_abs_det hP hW hdiag
    have habsR : ((∏ i, s i : ℤ) : ℝ) = |(A.det : ℝ)| := by exact_mod_cast habs
    have hADR : (A.det : ℝ) = (D : ℝ) ^ r * (B.det : ℝ) := by
      simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using
        congrArg (fun q : ℚ => (q : ℝ)) hAD
    have hDR : (0 : ℝ) < D := by exact_mod_cast hD
    rw [habsR, hADR, abs_mul, abs_pow, abs_of_pos hDR]
    rw [div_pow]
    field_simp
    simp
  refine ⟨a, ?_, ?_⟩
  · intro ℓ
    let M := snfUnshear P * chainMatrix (fun i => t ℓ * s i)
    have hsat : ∀ c : Fin (r + 1) → ℤ,
        dotProduct (a ℓ) c = 0 → ∃ z, M *ᵥ z = c :=
      transferWeights_saturated P U hPU s (t ℓ)
    have hMR : M.map (Int.castRingHom ℝ) =
        (t ℓ : ℝ) • (zeroSumLift (A * W)).map (Int.castRingHom ℝ) - E := by
      ext i j
      dsimp [M, E]
      have h := congrFun (congrFun
        (transferMatrix_affine P A W s hdiag (t ℓ)) i) j
      exact_mod_cast h
    have hM : M.map (Int.castRingHom ℝ) =
        ((D : ℝ) * (t ℓ : ℝ)) • zeroSumLift F - E := by
      rw [hMR, hmapLift, smul_smul, mul_comm (t ℓ : ℝ) (D : ℝ)]
    have ht0 : (0 : ℝ) ≤ (t ℓ : ℝ) := by
      exact_mod_cast ternaryScale_nonneg D K ℓ
    have hscale : ((3 ^ ℓ : ℕ) : ℝ) + K ≤ (D : ℝ) * (t ℓ : ℝ) := by
      simpa only [Nat.cast_pow, Nat.cast_ofNat, t] using ternaryScale_buffer hD K ℓ
    intro c hc hsum
    change dotProduct (a ℓ) c = 0 at hsum
    exact integer_kernel_no_small_relation (a ℓ) M hsat F E hadmF K
      ((D : ℝ) * (t ℓ : ℝ)) (by positivity) hK hM (3 ^ ℓ) (by positivity) hscale c hc hsum
  · intro i
    simpa only [hlead] using transferWeights_limit_three U s t (1 / (D : ℝ))
      (ternaryScale_limit hD hK0) i

end ErdosSarkozy817
