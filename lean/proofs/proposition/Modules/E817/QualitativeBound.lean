import E817.CubeGadgets
import E817.TernaryTransfer
import E817.TernaryWitness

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

open ErdosCounter Matrix Finset

/-- The Astra gadget construction gives positive-dimensional cube-admissible
matrices with arbitrarily small nonzero determinant. -/
theorem exists_small_cubeAdmissible {η : ℝ} (hη : 0 < η) :
    ∃ r : ℕ, 0 < r ∧ ∃ B : Matrix (Fin r) (Fin r) ℚ,
      B.det ≠ 0 ∧ CubeAdmissible B ∧ |(B.det : ℝ)| < η := by
  classical
  obtain ⟨k, hk, b, hb, hodd, hsmall⟩ := exists_odd_cycle_small_normalized_det hη
  obtain ⟨F, hheight, hdet⟩ : ∃ F : CubeGadget (Fin (b ^ k)),
      F.height = (3 / 2 : ℚ) ^ k ∧
      F.H.det = (1 + (1 / 2 : ℚ) ^ b) ^ (∑ j ∈ range k, b ^ j) := by
    simpa only [Fintype.card_fin, oddCycleGadget_height, oddCycleGadget_det] using
      CubeGadget.exists_iterate_fin_of_card_eq
        (oddCycleGadget b hb hodd) (Fintype.card_fin b) k
  have hcard : 2 ≤ Fintype.card (Fin (b ^ k)) := by
    rw [Fintype.card_fin]
    obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
    have hp : 0 < b ^ l := pow_pos (by omega : 0 < b) _
    rw [pow_succ]
    nlinarith
  obtain ⟨r, hr, B, hB, hadm, hratio⟩ := exists_gadget_minor F hcard
  refine ⟨r, hr, B, hB, hadm, ?_⟩
  rw [hratio, hdet, hheight]
  norm_num only [Rat.cast_pow, Rat.cast_add, Rat.cast_div, Rat.cast_ofNat]
  exact hsmall

/-! ## Finite-family asymptotics -/

/-- A finite family of eventual statements holds eventually simultaneously. -/
theorem eventually_forall_fin :
    ∀ (d : ℕ) (P : ℕ → Fin d → Prop),
      (∀ i, ∀ᶠ ℓ : ℕ in atTop, P ℓ i) →
      ∀ᶠ ℓ : ℕ in atTop, ∀ i, P ℓ i := by
  intro d
  induction d with
  | zero =>
      intro P h
      filter_upwards [] with ℓ
      intro i
      exact Fin.elim0 i
  | succ d ih =>
      intro P h
      have h0 : ∀ᶠ ℓ : ℕ in atTop, P ℓ 0 := h 0
      have hs : ∀ᶠ ℓ : ℕ in atTop, ∀ i : Fin d, P ℓ i.succ := by
        apply ih (fun ℓ i => P ℓ i.succ)
        intro i
        exact h i.succ
      filter_upwards [h0, hs] with ℓ hℓ0 hℓs
      intro i
      refine Fin.cases hℓ0 ?_ i
      intro j
      exact hℓs j

/-- Pointwise convergence of a finite family to the same limit gives a uniform eventual upper bound. -/
theorem eventually_uniform_lt_of_tendsto {d : ℕ}
    (f : Fin d → ℕ → ℝ) {L c : ℝ} (hLc : L < c)
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 L)) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ i, f i ℓ < c := by
  apply eventually_forall_fin d (fun ℓ i => f i ℓ < c)
  intro i
  exact (hf i).eventually (eventually_lt_nhds hLc)

/-- Positivity of a positive common limit is eventually uniform over finitely many coordinates. -/
theorem eventually_uniform_pos_of_tendsto {d : ℕ}
    (f : Fin d → ℕ → ℝ) {L : ℝ} (hL : 0 < L)
    (hf : ∀ i, Tendsto (f i) atTop (𝓝 L)) :
    ∀ᶠ ℓ : ℕ in atTop, ∀ i, 0 < f i ℓ := by
  apply eventually_forall_fin d (fun ℓ i => 0 < f i ℓ)
  intro i
  exact (hf i).eventually_const_lt hL

/-! ## Quantitative base-three bound -/

/-- A normalized coefficient bound at ternary scale yields the required bound
for every base-three lifted coefficient. -/
theorem liftedCoeff_real_le_target_of_three_normalized_lt
    {d r ℓ : ℕ} (hℓ : 0 < ℓ)
    (a : Fin d → ℕ) {ε : ℝ} (hε : 0 < ε)
    (hnorm : ∀ i,
      (a i : ℝ) / (((3 : ℝ) ^ ℓ) ^ r) < 3 * ε) :
    ∀ p : Fin d × Fin ℓ,
      (liftedCoeff a p : ℝ) ≤ ε * (3 : ℝ) ^ ((r + 1) * ℓ) := by
  intro p
  have hden : 0 < (((3 : ℝ) ^ ℓ) ^ r) := by positivity
  have hai0 : (a p.1 : ℝ) < (3 * ε) * (((3 : ℝ) ^ ℓ) ^ r) :=
    (div_lt_iff₀ hden).mp (hnorm p.1)
  have hscale : (3 * ε) * (((3 : ℝ) ^ ℓ) ^ r) =
      3 * ε * (3 : ℝ) ^ (r * ℓ) := by
    calc
      (3 * ε) * (((3 : ℝ) ^ ℓ) ^ r)
          = 3 * ε * (3 : ℝ) ^ (ℓ * r) := by rw [← pow_mul]
      _ = 3 * ε * (3 : ℝ) ^ (r * ℓ) := by rw [Nat.mul_comm ℓ r]
  have hai : (a p.1 : ℝ) < 3 * ε * (3 : ℝ) ^ (r * ℓ) := by
    simpa [hscale] using hai0
  have hj : p.2.val ≤ ℓ - 1 := by omega
  have hpowNat : 3 ^ p.2.val ≤ 3 ^ (ℓ - 1) :=
    Nat.pow_le_pow_right (by norm_num) hj
  have hpowReal : (3 : ℝ) ^ p.2.val ≤ (3 : ℝ) ^ (ℓ - 1) := by
    exact_mod_cast hpowNat
  have hleft : (liftedCoeff a p : ℝ) ≤
      (3 : ℝ) ^ (ℓ - 1) * (a p.1 : ℝ) := by
    simp only [liftedCoeff, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right hpowReal (by positivity)
  have hmid :
      (3 : ℝ) ^ (ℓ - 1) * (a p.1 : ℝ) <
        (3 : ℝ) ^ (ℓ - 1) * (3 * ε * (3 : ℝ) ^ (r * ℓ)) :=
    mul_lt_mul_of_pos_left hai (pow_pos (by norm_num) _)
  have hpowprod :
      (3 : ℝ) ^ (ℓ - 1) * (3 * (3 : ℝ) ^ (r * ℓ)) =
        (3 : ℝ) ^ ((r + 1) * ℓ) := by
    calc
      (3 : ℝ) ^ (ℓ - 1) * (3 * (3 : ℝ) ^ (r * ℓ))
          = ((3 : ℝ) ^ (ℓ - 1) * 3) * (3 : ℝ) ^ (r * ℓ) := by ring
      _ = (3 : ℝ) ^ ℓ * (3 : ℝ) ^ (r * ℓ) := by
            have hs : ℓ - 1 + 1 = ℓ := by omega
            have hfirst : (3 : ℝ) ^ (ℓ - 1) * 3 = (3 : ℝ) ^ ℓ := by
              calc
                (3 : ℝ) ^ (ℓ - 1) * 3
                    = (3 : ℝ) ^ (ℓ - 1) * (3 : ℝ) ^ 1 := by norm_num
                _ = (3 : ℝ) ^ ((ℓ - 1) + 1) := by rw [← pow_add]
                _ = (3 : ℝ) ^ ℓ := by rw [hs]
            rw [hfirst]
      _ = (3 : ℝ) ^ (ℓ + r * ℓ) := by rw [← pow_add]
      _ = (3 : ℝ) ^ ((r + 1) * ℓ) := by
            congr 1
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have htarget :
      (3 : ℝ) ^ (ℓ - 1) * (3 * ε * (3 : ℝ) ^ (r * ℓ)) =
        ε * (3 : ℝ) ^ ((r + 1) * ℓ) := by
    calc
      (3 : ℝ) ^ (ℓ - 1) * (3 * ε * (3 : ℝ) ^ (r * ℓ))
          = ε * ((3 : ℝ) ^ (ℓ - 1) * (3 * (3 : ℝ) ^ (r * ℓ))) := by ring
      _ = ε * (3 : ℝ) ^ ((r + 1) * ℓ) := by rw [hpowprod]
  exact hleft.trans (le_of_lt (by simpa [htarget] using hmid))

/-- Convert a positive integer family at one scale into a witness bound. -/
private theorem g3_real_le_of_integer_family {r ℓ : ℕ} {ε : ℝ}
    (hε : 0 < ε) (hℓ : 0 < ℓ) (a : Fin (r + 1) → ℤ)
    (hrel : IntegerRelationFree a (3 ^ ℓ)) (hpos : ∀ i, 0 < a i)
    (hupper : ∀ i, (a i : ℝ) / (((3 : ℝ) ^ ℓ) ^ r) < 3 * ε) :
    (g3 ((r + 1) * ℓ) : ℝ) ≤ ε * (3 : ℝ) ^ ((r + 1) * ℓ) := by
  let b : Fin (r + 1) → ℕ := fun i => (a i).toNat
  have hnonneg : ∀ i : Fin (r + 1), 0 ≤ a i := fun i => (hpos i).le
  have hbpos : ∀ i : Fin (r + 1), 0 < b i := by
    intro i
    have hcastZ : ((a i).toNat : ℤ) = a i :=
      Int.toNat_of_nonneg (hnonneg i)
    have hposZ : (0 : ℤ) < ((a i).toNat : ℤ) := by
      simpa [hcastZ] using hpos i
    exact_mod_cast hposZ
  have hfree : ErdosCounter.RelationFree b (3 ^ ℓ) := by
    intro c hc hsum
    refine hrel c hc ?_
    calc
      (∑ i, a i * c i) = ∑ i, (b i : ℤ) * c i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hbcast : (b i : ℤ) = a i := by
          dsimp [b]
          exact Int.toNat_of_nonneg (hnonneg i)
        rw [hbcast]
      _ = 0 := hsum
  have hbox : BoxInjective b (3 ^ ℓ) := boxInjective_of_relationFree b hfree
  have hnormb : ∀ i : Fin (r + 1),
      (b i : ℝ) / (((3 : ℝ) ^ ℓ) ^ r) < 3 * ε := by
    intro i
    have hcastZ : ((a i).toNat : ℤ) = a i :=
      Int.toNat_of_nonneg (hnonneg i)
    have hcastR : ((a i).toNat : ℝ) = (a i : ℝ) := by
      exact_mod_cast hcastZ
    simpa [b, hcastR] using hupper i
  have hX : 0 ≤ ε * (3 : ℝ) ^ ((r + 1) * ℓ) := by positivity
  apply g3_real_le_of_boxInjective b hbpos hbox hX
  exact liftedCoeff_real_le_target_of_three_normalized_lt hℓ b hε hnormb

/-- The qualitative subsequence bound from Costa's certificate. -/
theorem theorem1_1 {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, 2 ≤ d ∧
      ∀ᶠ ℓ : ℕ in atTop,
        (g3 (d * ℓ) : ℝ) ≤ ε * (3 : ℝ) ^ (d * ℓ) := by
  have hη : 0 < 3 * ε := mul_pos (by norm_num) hε
  obtain ⟨r, hr, B, hB, hadm, hdetSmall⟩ := exists_small_cubeAdmissible hη
  obtain ⟨a, hrel, hlim⟩ := exists_integer_ternary_transfer_family B hB hadm
  let δ : ℝ := |(B.det : ℝ)|
  have hδpos : 0 < δ := by
    dsimp [δ]
    have hBreal : (B.det : ℝ) ≠ 0 := by exact_mod_cast hB
    exact abs_pos.mpr hBreal
  have hupper : ∀ᶠ ℓ : ℕ in atTop, ∀ i : Fin (r + 1),
      (a ℓ i : ℝ) / (((3 : ℝ) ^ ℓ) ^ r) < 3 * ε := by
    refine eventually_uniform_lt_of_tendsto
      (fun i ℓ => (a ℓ i : ℝ) / (((3 : ℝ) ^ ℓ) ^ r))
      (L := δ) (c := 3 * ε) ?_ ?_
    · simpa [δ] using hdetSmall
    · intro i
      simpa [δ] using hlim i
  have hposNorm : ∀ᶠ ℓ : ℕ in atTop, ∀ i : Fin (r + 1),
      0 < (a ℓ i : ℝ) / (((3 : ℝ) ^ ℓ) ^ r) := by
    refine eventually_uniform_pos_of_tendsto
      (fun i ℓ => (a ℓ i : ℝ) / (((3 : ℝ) ^ ℓ) ^ r))
      (L := δ) hδpos ?_
    intro i
    simpa [δ] using hlim i
  have hposInt : ∀ᶠ ℓ : ℕ in atTop, ∀ i : Fin (r + 1), 0 < a ℓ i := by
    filter_upwards [hposNorm] with ℓ hℓ
    intro i
    have hden : 0 < (((3 : ℝ) ^ ℓ) ^ r) := by positivity
    have hm : 0 <
        ((a ℓ i : ℝ) / (((3 : ℝ) ^ ℓ) ^ r)) * (((3 : ℝ) ^ ℓ) ^ r) :=
      mul_pos (hℓ i) hden
    have heq :
        ((a ℓ i : ℝ) / (((3 : ℝ) ^ ℓ) ^ r)) * (((3 : ℝ) ^ ℓ) ^ r) =
          (a ℓ i : ℝ) := by
      field_simp
    rw [heq] at hm
    exact_mod_cast hm
  have hℓpos : ∀ᶠ ℓ : ℕ in atTop, 0 < ℓ := by
    exact eventually_gt_atTop 0
  refine ⟨r + 1, by omega, ?_⟩
  filter_upwards [hupper, hposInt, hℓpos] with ℓ hupperℓ hposℓ hℓ
  exact g3_real_le_of_integer_family hε hℓ (a ℓ) (hrel ℓ) hposℓ hupperℓ

end ErdosSarkozy817
