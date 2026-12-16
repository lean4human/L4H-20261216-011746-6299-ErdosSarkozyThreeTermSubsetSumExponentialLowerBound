import Mathlib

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

open Finset Matrix

namespace ErdosCounter

/-- The cyclic permutation matrix: its column `j` is the standard basis vector
with index `(j + 1) % b`. The definition also makes sense for `b = 0`. -/
def cycleShift (R : Type*) [Zero R] [One R] (b : ℕ) : Matrix (Fin b) (Fin b) R :=
  fun i j ↦ if i.val = (j.val + 1) % b then 1 else 0

/-- Identity plus a scalar multiple of the cyclic shift. -/
def cycleMatrix {R : Type*} [Ring R] (b : ℕ) (t : R) : Matrix (Fin b) (Fin b) R :=
  1 + t • cycleShift R b

@[simp] theorem cycleMatrix_apply {R : Type*} [Ring R] (b : ℕ) (t : R)
    (i j : Fin b) :
    cycleMatrix b t i j = (if i = j then 1 else 0) +
      (if i.val = (j.val + 1) % b then t else 0) := by
  simp only [cycleMatrix, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
    cycleShift, smul_eq_mul]
  split_ifs <;> simp

private theorem cycle_mod_succ {b : ℕ} (j : Fin b) :
    (j.val + 1) % b = if j.val + 1 = b then 0 else j.val + 1 := by
  by_cases h : j.val + 1 = b
  · simp [h]
  · rw [if_neg h, Nat.mod_eq_of_lt (by omega)]

@[simp] theorem cycleMatrix_diag {R : Type*} [Ring R] {b : ℕ} (hb : 2 ≤ b)
    (t : R) (i : Fin b) : cycleMatrix b t i i = 1 := by
  have h : i.val ≠ (i.val + 1) % b := by
    rw [cycle_mod_succ]
    split_ifs <;> omega
  simp [h]

private theorem cycleMatrix_minor_zero_det {R : Type*} [CommRing R]
    (n : ℕ) (hn : 1 ≤ n) (t : R) :
    ((cycleMatrix (n + 1) t).submatrix Fin.succ Fin.succ).det = 1 := by
  rw [Matrix.det_of_lowerTriangular]
  · simp only [Matrix.submatrix_apply, cycleMatrix_diag (by omega : 2 ≤ n + 1),
      Finset.prod_const_one]
  · intro i j hij
    have hij' : i.val < j.val := hij
    have hne : i.succ ≠ j.succ := by simpa using (ne_of_lt hij : i ≠ j)
    have hshift : i.succ.val ≠ (j.succ.val + 1) % (n + 1) := by
      rw [cycle_mod_succ]
      simp only [Fin.val_succ]
      split_ifs <;> omega
    simp only [Matrix.submatrix_apply, cycleMatrix_apply, if_neg hne, if_neg hshift,
      add_zero]

private theorem cycleMatrix_minor_last_det {R : Type*} [CommRing R]
    (n : ℕ) (t : R) :
    ((cycleMatrix (n + 1) t).submatrix Fin.succ Fin.castSucc).det = t ^ n := by
  rw [Matrix.det_of_upperTriangular]
  · have hdiag : ∀ i : Fin n, cycleMatrix (n + 1) t i.succ i.castSucc = t := by
      intro i
      have hne : i.succ ≠ i.castSucc := by
        intro h
        have := congrArg Fin.val h
        simp only [Fin.val_succ, Fin.val_castSucc] at this
        omega
      have hshift : i.succ.val = (i.castSucc.val + 1) % (n + 1) := by
        rw [Nat.mod_eq_of_lt (by simp only [Fin.val_castSucc]; omega)]
        rfl
      simp only [cycleMatrix_apply, if_neg hne, if_pos hshift, zero_add]
    simp only [Matrix.submatrix_apply, hdiag, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · intro i j hij
    have hij' : j.val < i.val := hij
    have hne : i.succ ≠ j.castSucc := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_succ, Fin.val_castSucc] at this
      omega
    have hshift : i.succ.val ≠ (j.castSucc.val + 1) % (n + 1) := by
      rw [Nat.mod_eq_of_lt (by simp only [Fin.val_castSucc]; omega)]
      simp only [Fin.val_succ, Fin.val_castSucc]
      omega
    simp only [Matrix.submatrix_apply, cycleMatrix_apply, if_neg hne, if_neg hshift,
      add_zero]

/-- A first-row expansion formula for the cyclic matrix. -/
theorem det_cycleMatrix_succ {R : Type*} [CommRing R]
    (n : ℕ) (hn : 1 ≤ n) (t : R) :
    (cycleMatrix (n + 1) t).det = 1 + (-1 : R) ^ n * t ^ (n + 1) := by
  have hne : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hlast : cycleMatrix (n + 1) t 0 (Fin.last n) = t := by
    simp [hne]
  rw [Matrix.det_succ_row_zero]
  rw [Finset.sum_eq_add_of_mem (0 : Fin (n + 1)) (Fin.last n)
    (Finset.mem_univ _) (Finset.mem_univ _) hne]
  · simp only [Fin.val_zero, pow_zero, cycleMatrix_diag (by omega : 2 ≤ n + 1),
      mul_one, Fin.succAbove_zero, cycleMatrix_minor_zero_det n hn t,
      Fin.val_last, hlast, Fin.succAbove_last, cycleMatrix_minor_last_det]
    rw [pow_succ]
    ring
  · intro j _ hj
    have hzero : cycleMatrix (n + 1) t 0 j = 0 := by
      have hne' : (0 : Fin (n + 1)) ≠ j := Ne.symm hj.1
      have hshift : (0 : Fin (n + 1)).val ≠ (j.val + 1) % (n + 1) := by
        rw [cycle_mod_succ]
        have hjlast : j.val ≠ n := by
          intro h
          exact hj.2 (Fin.ext h)
        split_ifs <;> simp only [Fin.val_zero] <;> omega
      simp only [cycleMatrix_apply, if_neg hne', if_neg hshift, add_zero]
    simp only [hzero, mul_zero, zero_mul]

/-- The determinant formula for an odd cycle. -/
theorem det_cycleMatrix_odd {R : Type*} [CommRing R] {b : ℕ}
    (hb : 3 ≤ b) (hodd : Odd b) (t : R) :
    (cycleMatrix b t).det = 1 + t ^ b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  rw [det_cycleMatrix_succ n (by omega)]
  have hn : Even n := by
    obtain ⟨m, hm⟩ := hodd
    exact ⟨m, by omega⟩
  rw [hn.neg_one_pow, one_mul]

/-- The rational matrix used for the odd-cycle counterexample. -/
def cycleB (b : ℕ) : Matrix (Fin b) (Fin b) ℚ := cycleMatrix b (1 / 2 : ℚ)

/-- The odd-cycle determinant is `1 + 2⁻ᵇ`. -/
theorem det_cycleB {b : ℕ} (hb : 3 ≤ b) (hodd : Odd b) :
    (cycleB b).det = 1 + (1 / 2 : ℚ) ^ b :=
  det_cycleMatrix_odd hb hodd _

/-- The anchor-coordinate change: keep nonanchor coordinates, and replace
coordinate zero by coordinate zero minus the sum of all other coordinates. -/
def cycleAnchorU (R : Type*) [Ring R] (b : ℕ) : Matrix (Fin b) (Fin b) R :=
  fun i j ↦ if i = j then 1 else if i.val = 0 then -1 else 0

@[simp] theorem cycleAnchorU_diag {R : Type*} [Ring R] (b : ℕ) (i : Fin b) :
    cycleAnchorU R b i i = 1 := by
  simp [cycleAnchorU]

/-- The anchor-coordinate change is unipotent and has determinant one. -/
@[simp] theorem det_cycleAnchorU {R : Type*} [CommRing R] (b : ℕ) :
    (cycleAnchorU R b).det = 1 := by
  rw [Matrix.det_of_upperTriangular]
  · simp
  · intro i j hij
    have hne : i ≠ j := ne_of_gt hij
    have hi : i.val ≠ 0 := by
      have hij' : j.val < i.val := hij
      omega
    simp [cycleAnchorU, hne, hi]

/-- The nonanchor coordinates are unchanged. -/
theorem cycleAnchorU_mulVec_of_ne_zero {R : Type*} [Ring R] (b : ℕ)
    (x : Fin b → R) (i : Fin b) (hi : i.val ≠ 0) :
    (cycleAnchorU R b *ᵥ x) i = x i := by
  simp [Matrix.mulVec, dotProduct, cycleAnchorU, hi, ite_mul]

/-- The zeroth coordinate subtracts the sum of the nonanchor coordinates. -/
theorem cycleAnchorU_mulVec_zero {R : Type*} [Ring R] (b : ℕ) [NeZero b]
    (x : Fin b → R) :
    (cycleAnchorU R b *ᵥ x) 0 = x 0 - ∑ j ∈ Finset.univ.erase 0, x j := by
  change (∑ j, cycleAnchorU R b 0 j * x j) = _
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin b))]
  have hsum : (∑ j ∈ Finset.univ.erase (0 : Fin b), cycleAnchorU R b 0 j * x j) =
      -∑ j ∈ Finset.univ.erase (0 : Fin b), x j := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hne : (0 : Fin b) ≠ j := Ne.symm (Finset.mem_erase.mp hj).1
    simp [cycleAnchorU, hne]
  rw [hsum, cycleAnchorU_diag, one_mul]
  exact (sub_eq_neg_add _ _).symm

/-- The complete rational anchor matrix, as a product of the cycle matrix and
the determinant-one anchor-coordinate change. -/
def cycleAnchorH (b : ℕ) : Matrix (Fin b) (Fin b) ℚ :=
  cycleB b * cycleAnchorU ℚ b

/-- Passing to the full anchor matrix preserves the odd-cycle determinant. -/
theorem det_cycleAnchorH {b : ℕ} (hb : 3 ≤ b) (hodd : Odd b) :
    (cycleAnchorH b).det = 1 + (1 / 2 : ℚ) ^ b := by
  simp only [cycleAnchorH, Matrix.det_mul, det_cycleAnchorU, mul_one, det_cycleB hb hodd]

end ErdosCounter

open Filter Finset
open scoped Topology

namespace ErdosCounter

/-- The exponent in a depth-`k` recursive determinant with branching number `b`. -/
def cycleDetExponent (b k : ℕ) : ℕ := ∑ j ∈ Finset.range k, b ^ j

@[simp] theorem cycleDetExponent_zero (b : ℕ) : cycleDetExponent b 0 = 0 := by
  simp [cycleDetExponent]

@[simp] theorem cycleDetExponent_succ (b k : ℕ) :
    cycleDetExponent b (k + 1) = cycleDetExponent b k + b ^ k := by
  simp [cycleDetExponent, Finset.sum_range_succ]

/-- The recurrence of the geometric exponent, in the form used in recursive gadgets. -/
theorem cycleDetExponent_succ_mul (b k : ℕ) :
    cycleDetExponent b (k + 1) = 1 + b * cycleDetExponent b k := by
  simp only [cycleDetExponent, Finset.sum_range_succ', pow_succ',
    Finset.mul_sum, pow_zero]
  exact add_comm _ _

/-- A convenient polynomial bound on the geometric-sum exponent. -/
theorem cycleDetExponent_lt_pow {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    cycleDetExponent b k < b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [cycleDetExponent_succ, pow_succ]
    calc
      cycleDetExponent b k + b ^ k < b ^ k + b ^ k := Nat.add_lt_add_right ih _
      _ ≤ b ^ k * b := by nlinarith [Nat.zero_le (b ^ k)]

/-- The closed-form determinant is bounded by an exponential with a vanishing
exponent as the branching number grows. -/
theorem cycleDet_pow_le_exp {b : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (1 + (1 / 2 : ℝ) ^ b) ^ cycleDetExponent b k ≤
      Real.exp ((b : ℝ) ^ k * (1 / 2 : ℝ) ^ b) := by
  calc
    (1 + (1 / 2 : ℝ) ^ b) ^ cycleDetExponent b k ≤
        (Real.exp ((1 / 2 : ℝ) ^ b)) ^ cycleDetExponent b k := by
      apply pow_le_pow_left₀ (by positivity)
      simpa [add_comm] using Real.add_one_le_exp ((1 / 2 : ℝ) ^ b)
    _ = Real.exp ((cycleDetExponent b k : ℝ) * (1 / 2 : ℝ) ^ b) :=
      (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp ((b : ℝ) ^ k * (1 / 2 : ℝ) ^ b) := by
      apply Real.exp_le_exp.mpr
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (cycleDetExponent_lt_pow hb k).le

/-- For each fixed depth, the determinant is eventually smaller than `2`. -/
theorem cycleDet_eventually_lt_two (k : ℕ) :
    ∀ᶠ b : ℕ in atTop, (1 + (1 / 2 : ℝ) ^ b) ^ cycleDetExponent b k < 2 := by
  have hlim : Tendsto (fun b : ℕ ↦ Real.exp ((b : ℝ) ^ k * (1 / 2 : ℝ) ^ b))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_pow_const_mul_const_pow_of_lt_one k
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
  filter_upwards [hlim.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2)),
    eventually_ge_atTop 2] with b hb hb2
  exact (cycleDet_pow_le_exp hb2 k).trans_lt hb

/-- Arbitrarily small normalized recursive determinant, with positive depth and
an odd branching number at least three. This is the scalar form used by the
recursive counterexample. -/
theorem exists_odd_cycle_small_normalized_det {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 0 < k ∧ ∃ b : ℕ, 3 ≤ b ∧ Odd b ∧
      (1 + (1 / 2 : ℝ) ^ b) ^ (∑ j ∈ Finset.range k, b ^ j) /
        (3 / 2 : ℝ) ^ k < ε := by
  have hlim : Tendsto (fun k : ℕ ↦ (2 : ℝ) / (3 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3 / 2)).const_div_atTop 2
  obtain ⟨k, hk, hkε⟩ :=
    ((eventually_gt_atTop 0).and (hlim.eventually (gt_mem_nhds hε))).exists
  obtain ⟨N, hN⟩ := eventually_atTop.mp (cycleDet_eventually_lt_two k)
  let b := 2 * (N + 1) + 1
  have hbN : N ≤ b := by dsimp [b]; omega
  refine ⟨k, hk, b, ?_, ?_, ?_⟩
  · dsimp [b]; omega
  · exact ⟨N + 1, rfl⟩
  · have hbdet := hN b hbN
    change (1 + (1 / 2 : ℝ) ^ b) ^ cycleDetExponent b k / (3 / 2 : ℝ) ^ k < ε
    exact (div_lt_div_of_pos_right hbdet (by positivity)).trans hkε

end ErdosCounter

/- # Rational cube gadgets with a distinguished real coordinate -/

namespace ErdosCounter

open Matrix

/-- A rational full-rank cube packing together with an all-real strip property.
The nonanchor columns span a lattice in the zero-sum hyperplane. -/
structure CubeGadget (ι : Type*) [Fintype ι] [DecidableEq ι] where
  H : Matrix ι ι ℚ
  anchor : ι
  height : ℚ
  height_pos : 0 < height
  det_pos : 0 < H.det
  sum_mulVec : ∀ x : ι → ℚ, ∑ i, (H *ᵥ x) i = height * x anchor
  strip : ∀ x : ι → ℚ, (∀ i, i ≠ anchor → ∃ z : ℤ, x i = (z : ℚ)) →
    (∀ i, |(H *ᵥ x) i| < 1) → |x anchor| < 1
  admissible : ∀ z : ι → ℤ,
    (∀ i, |(H *ᵥ (fun j => (z j : ℚ))) i| < 1) → z = 0

end ErdosCounter

namespace ErdosCounter

open Finset Matrix

private theorem cycleShift_mulVec_zero (n : ℕ) (z : Fin (n + 1) → ℚ) :
    (cycleShift ℚ (n + 1) *ᵥ z) 0 = z (Fin.last n) := by
  change (∑ j, (if (0 : Fin (n + 1)).val = (j.val + 1) % (n + 1)
    then (1 : ℚ) else 0) * z j) = _
  rw [Finset.sum_eq_single (Fin.last n)]
  · simp
  · intro j _ hj
    have hj' : j.val ≠ n := fun h => hj (Fin.ext h)
    have hlt : j.val + 1 < n + 1 := by omega
    simp [Nat.mod_eq_of_lt hlt]
  · simp

private theorem cycleShift_mulVec_succ (n : ℕ) (z : Fin (n + 1) → ℚ)
    (i : Fin n) :
    (cycleShift ℚ (n + 1) *ᵥ z) i.succ = z i.castSucc := by
  change (∑ j, (if i.succ.val = (j.val + 1) % (n + 1)
    then (1 : ℚ) else 0) * z j) = _
  rw [Finset.sum_eq_single i.castSucc]
  · simp [Nat.mod_eq_of_lt (show i.val + 1 < n + 1 by omega)]
  · intro j _ hj
    have hne : i.succ.val ≠ (j.val + 1) % (n + 1) := by
      by_cases hjlast : j.val = n
      · simp [hjlast]
      · rw [Nat.mod_eq_of_lt (show j.val + 1 < n + 1 by omega)]
        intro h
        apply hj
        apply Fin.ext
        simp only [Fin.val_succ, Fin.val_castSucc] at h ⊢
        omega
    simp only [if_neg hne, zero_mul]
  · simp

/-- The closing edge of the cycle. -/
theorem cycleB_mulVec_zero (n : ℕ) (z : Fin (n + 1) → ℚ) :
    (cycleB (n + 1) *ᵥ z) 0 = z 0 + (1 / 2 : ℚ) * z (Fin.last n) := by
  simp [cycleB, cycleMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
    cycleShift_mulVec_zero]

/-- The ordinary edges of the cycle. -/
theorem cycleB_mulVec_succ (n : ℕ) (z : Fin (n + 1) → ℚ) (i : Fin n) :
    (cycleB (n + 1) *ᵥ z) i.succ = z i.succ + (1 / 2 : ℚ) * z i.castSucc := by
  simp [cycleB, cycleMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
    cycleShift_mulVec_succ]

/-- A maximum-coordinate argument bounds every short cycle coordinate by two. -/
theorem cycleB_short_coord_lt_two (n : ℕ) (z : Fin (n + 1) → ℚ)
    (hz : ∀ i, |(cycleB (n + 1) *ᵥ z) i| < 1) : ∀ i, |z i| < 2 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => |z i|)
    (Finset.univ_nonempty : (Finset.univ : Finset (Fin (n + 1))).Nonempty)
  have hmax : ∀ i, |z i| ≤ |z j| := fun i => hj i (Finset.mem_univ i)
  have hprev : ∃ k, |z j + (1 / 2 : ℚ) * z k| < 1 := by
    refine Fin.cases ?_ (fun i => ?_) j
    · exact ⟨Fin.last n, by simpa only [cycleB_mulVec_zero] using hz 0⟩
    · exact ⟨i.castSucc, by simpa only [cycleB_mulVec_succ] using hz i.succ⟩
  obtain ⟨k, hk⟩ := hprev
  have htriangle : |z j| ≤ |z j + (1 / 2 : ℚ) * z k| + (1 / 2 : ℚ) * |z k| := by
    have h := abs_add_le (z j + (1 / 2 : ℚ) * z k) (-(1 / 2 : ℚ) * z k)
    norm_num [abs_mul] at h
    convert h using 1
  have hjlt : |z j| < 2 := by linarith [hmax k]
  exact fun i => lt_of_le_of_lt (hmax i) hjlt

private theorem integral_ternary {q : ℚ} (hq : ∃ k : ℤ, q = (k : ℚ))
    (h : |q| < 2) : q = -1 ∨ q = 0 ∨ q = 1 := by
  obtain ⟨k, rfl⟩ := hq
  have hk : |k| < 2 := by exact_mod_cast h
  have hb := abs_lt.mp hk
  have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl | rfl <;> norm_num

private theorem ternary_next_zero {p q : ℚ}
    (hq : q = -1 ∨ q = 0 ∨ q = 1)
    (hshort : |q + (1 / 2 : ℚ) * p| < 1) (hp : p = 0) : q = 0 := by
  subst p
  rcases hq with rfl | rfl | rfl <;> norm_num at *

private theorem ternary_next_nonzero {p q : ℚ}
    (hp : p = -1 ∨ p = 0 ∨ p = 1) (hq : q = -1 ∨ q = 0 ∨ q = 1)
    (hshort : |q + (1 / 2 : ℚ) * p| < 1) (hne : q ≠ 0) : q = -p := by
  rcases hp with rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl <;> norm_num at *

/-- Zero propagates forward through an integral short chain. -/
private theorem chain_zero (n : ℕ) (z : Fin (n + 1) → ℚ)
    (ht : ∀ i : Fin n, z i.succ = -1 ∨ z i.succ = 0 ∨ z i.succ = 1)
    (hs : ∀ i : Fin n, |z i.succ + (1 / 2 : ℚ) * z i.castSucc| < 1)
    (hzero : z 0 = 0) : z = 0 := by
  funext i
  exact Fin.induction hzero (fun j hj => ternary_next_zero (ht j) (hs j) hj) i

/-- If the initial coordinate is nonnegative, the sum of the subsequent
integral coordinates is either zero (with a nonnegative last coordinate), or
minus one (with a nonpositive last coordinate). -/
private theorem chain_sum (n : ℕ) (z : Fin (n + 1) → ℚ) (hzero : 0 ≤ z 0)
    (ht : ∀ i : Fin n, z i.succ = -1 ∨ z i.succ = 0 ∨ z i.succ = 1)
    (hs : ∀ i : Fin n, |z i.succ + (1 / 2 : ℚ) * z i.castSucc| < 1) :
    ((∑ i : Fin n, z i.succ) = 0 ∧ 0 ≤ z (Fin.last n)) ∨
      ((∑ i : Fin n, z i.succ) = -1 ∧ z (Fin.last n) ≤ 0) := by
  induction n with
  | zero =>
    left
    simpa using hzero
  | succ n ih =>
    have hrec := ih (fun i => z i.castSucc) (by simpa using hzero)
      (fun i => by simpa only [Fin.castSucc_succ] using ht i.castSucc)
      (fun i => by simpa only [Fin.castSucc_succ] using hs i.castSucc)
    have hlast := ht (Fin.last n)
    have hedge := abs_lt.mp (hs (Fin.last n))
    simp only [Fin.succ_last] at hlast hedge
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.succ_castSucc, Fin.succ_last]
    rcases hrec with ⟨hsum, hprev⟩ | ⟨hsum, hprev⟩
    · rcases hlast with hlast | hlast | hlast
      · right
        constructor <;> linarith
      · left
        constructor <;> linarith
      · exfalso
        linarith [hedge.2]
    · rcases hlast with hlast | hlast | hlast
      · exfalso
        linarith [hedge.1]
      · right
        constructor <;> linarith
      · left
        constructor <;> linarith

/-- A nonzero last coordinate forces the entire integral chain to alternate. -/
private theorem chain_alternates (n : ℕ) (z : Fin (n + 1) → ℚ)
    (ht : ∀ i, z i = -1 ∨ z i = 0 ∨ z i = 1)
    (hs : ∀ i : Fin n, |z i.succ + (1 / 2 : ℚ) * z i.castSucc| < 1)
    (hne : z (Fin.last n) ≠ 0) : z (Fin.last n) = (-1 : ℚ) ^ n * z 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hedge : z (Fin.last (n + 1)) = -z (Fin.last n).castSucc := by
      simpa only [Fin.succ_last] using ternary_next_nonzero
        (ht (Fin.last n).castSucc) (ht (Fin.last n).succ) (hs (Fin.last n))
        (by simpa only [Fin.succ_last] using hne)
    have hprev : z (Fin.last n).castSucc ≠ 0 := by
      intro h
      apply hne
      rw [hedge, h, neg_zero]
    have hrec := ih (fun i => z i.castSucc) (fun i => ht i.castSucc)
      (fun i => by simpa only [Fin.castSucc_succ] using hs i.castSucc) hprev
    simp only [Fin.castSucc_zero] at hrec
    rw [hedge, hrec]
    simp [pow_succ]

private theorem cycleB_strip_nonneg (n : ℕ) (z : Fin (n + 1) → ℚ)
    (hint : ∀ i : Fin n, ∃ k : ℤ, z i.succ = (k : ℚ))
    (hz : ∀ i, |(cycleB (n + 1) *ᵥ z) i| < 1) (hzero : 0 ≤ z 0) :
    |∑ i, z i| < 1 := by
  have hbound := cycleB_short_coord_lt_two n z hz
  have ht := fun i => integral_ternary (hint i) (hbound i.succ)
  have hs : ∀ i : Fin n, |z i.succ + (1 / 2 : ℚ) * z i.castSucc| < 1 := by
    intro i
    simpa only [cycleB_mulVec_succ] using hz i.succ
  by_cases heq : z 0 = 0
  · rw [chain_zero n z ht hs heq]
    simp
  · have hpos : 0 < z 0 := lt_of_le_of_ne hzero (Ne.symm heq)
    rcases chain_sum n z hzero ht hs with ⟨hsum, hlast⟩ | ⟨hsum, hlast⟩
    · rw [Fin.sum_univ_succ, hsum, add_zero]
      have hclose := abs_lt.mp (by simpa only [cycleB_mulVec_zero] using hz 0)
      apply abs_lt.mpr
      constructor <;> linarith
    · rw [Fin.sum_univ_succ, hsum]
      have hsmall := abs_lt.mp (hbound 0)
      apply abs_lt.mpr
      constructor <;> linarith

/-- The all-rational strip property for the cycle matrix. No oddness is needed:
only coordinate zero may be nonintegral, and the sum has absolute value below one. -/
theorem cycleB_strip {b : ℕ} [NeZero b] (z : Fin b → ℚ)
    (hint : ∀ i, i ≠ 0 → ∃ k : ℤ, z i = (k : ℚ))
    (hz : ∀ i, |(cycleB b *ᵥ z) i| < 1) : |∑ i, z i| < 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne b)
  have hint' : ∀ i : Fin n, ∃ k : ℤ, z i.succ = (k : ℚ) :=
    fun i => hint i.succ (Fin.succ_ne_zero i)
  by_cases hzero : 0 ≤ z 0
  · exact cycleB_strip_nonneg n z hint' hz hzero
  · have hneg := cycleB_strip_nonneg n (-z)
      (fun i => by
        obtain ⟨k, hk⟩ := hint' i
        exact ⟨-k, by simpa only [Pi.neg_apply, Int.cast_neg] using congrArg Neg.neg hk⟩)
      (fun i => by simpa only [Matrix.mulVec_neg, Pi.neg_apply, abs_neg] using hz i)
      (by simp only [Pi.neg_apply]; linarith)
    simpa only [Pi.neg_apply, Finset.sum_neg_distrib, abs_neg] using hneg

/-- An odd cycle has no nonzero integral vector with short image under `B`. -/
theorem cycleB_integral_short_eq_zero {b : ℕ} (hb : 3 ≤ b) (hodd : Odd b)
    (z : Fin b → ℚ) (hint : ∀ i, ∃ k : ℤ, z i = (k : ℚ))
    (hz : ∀ i, |(cycleB b *ᵥ z) i| < 1) : z = 0 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have ht := fun i => integral_ternary (hint i) (cycleB_short_coord_lt_two n z hz i)
  have hs : ∀ i : Fin n, |z i.succ + (1 / 2 : ℚ) * z i.castSucc| < 1 := by
    intro i
    simpa only [cycleB_mulVec_succ] using hz i.succ
  have hzero : z 0 = 0 := by
    by_contra hne
    have hclose : z 0 = -z (Fin.last n) := ternary_next_nonzero
      (ht (Fin.last n)) (ht 0) (by simpa only [cycleB_mulVec_zero] using hz 0) hne
    have hlast : z (Fin.last n) ≠ 0 := by
      intro h
      apply hne
      rw [hclose, h, neg_zero]
    have heven : Even n := by
      obtain ⟨m, hm⟩ := hodd
      exact ⟨m, by omega⟩
    have halt := chain_alternates n z ht hs hlast
    rw [heven.neg_one_pow, one_mul] at halt
    apply hne
    linarith
  exact chain_zero n z (fun i => ht i.succ) hs hzero

/-- Summing the cycle image multiplies the coordinate sum by `3/2`. -/
theorem sum_cycleB_mulVec (b : ℕ) (z : Fin b → ℚ) :
    (∑ i, (cycleB b *ᵥ z) i) = (3 / 2 : ℚ) * ∑ i, z i := by
  cases b with
  | zero => simp
  | succ n =>
    have hshift : (∑ i, (cycleShift ℚ (n + 1) *ᵥ z) i) = ∑ i, z i := by
      rw [Fin.sum_univ_succ, cycleShift_mulVec_zero]
      simp only [cycleShift_mulVec_succ]
      rw [Fin.sum_univ_castSucc z]
      ring
    simp only [cycleB, cycleMatrix, Matrix.add_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hshift]
    ring

/-- The anchor coordinate change converts the coordinate sum to coordinate zero. -/
theorem sum_cycleAnchorU_mulVec (b : ℕ) [NeZero b] (x : Fin b → ℚ) :
    (∑ i, (cycleAnchorU ℚ b *ᵥ x) i) = x 0 := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Fin b)),
    cycleAnchorU_mulVec_zero]
  have hsum : (∑ i ∈ Finset.univ.erase (0 : Fin b), (cycleAnchorU ℚ b *ᵥ x) i) =
      ∑ i ∈ Finset.univ.erase (0 : Fin b), x i := by
    apply Finset.sum_congr rfl
    intro i hi
    apply cycleAnchorU_mulVec_of_ne_zero
    intro h
    exact (Finset.mem_erase.mp hi).1 (Fin.ext h)
  rw [hsum]
  ring

/-- The anchor change preserves integral vectors. -/
theorem cycleAnchorU_mulVec_intCast (b : ℕ) (z : Fin b → ℤ) :
    (cycleAnchorU ℚ b *ᵥ (fun j => (z j : ℚ))) =
      (fun i => ((cycleAnchorU ℤ b *ᵥ z) i : ℚ)) := by
  funext i
  simp [Matrix.mulVec, dotProduct, cycleAnchorU, Int.cast_sum]

/-- The nonanchor columns of the complete matrix have sum zero. -/
theorem sum_cycleAnchorH_mulVec (b : ℕ) [NeZero b] (x : Fin b → ℚ) :
    (∑ i, (cycleAnchorH b *ᵥ x) i) = (3 / 2 : ℚ) * x 0 := by
  rw [cycleAnchorH, ← Matrix.mulVec_mulVec, sum_cycleB_mulVec, sum_cycleAnchorU_mulVec]

/-- The all-rational strip property after the anchor coordinate change. -/
theorem cycleAnchorH_strip (b : ℕ) [NeZero b] (x : Fin b → ℚ)
    (hint : ∀ i, i ≠ 0 → ∃ k : ℤ, x i = (k : ℚ))
    (hx : ∀ i, |(cycleAnchorH b *ᵥ x) i| < 1) : |x 0| < 1 := by
  have hint' : ∀ i, i ≠ 0 → ∃ k : ℤ, (cycleAnchorU ℚ b *ᵥ x) i = (k : ℚ) := by
    intro i hi
    rw [cycleAnchorU_mulVec_of_ne_zero b x i (fun h => hi (Fin.ext h))]
    exact hint i hi
  have hs := cycleB_strip (cycleAnchorU ℚ b *ᵥ x) hint'
    (by simpa only [Matrix.mulVec_mulVec, cycleAnchorH] using hx)
  simpa only [sum_cycleAnchorU_mulVec] using hs

/-- Integral admissibility after the determinant-one anchor change. -/
theorem cycleAnchorH_admissible {b : ℕ} (hb : 3 ≤ b) (hodd : Odd b)
    (z : Fin b → ℤ) (hz : ∀ i, |(cycleAnchorH b *ᵥ (fun j => (z j : ℚ))) i| < 1) :
    z = 0 := by
  have h := cycleB_integral_short_eq_zero hb hodd
    (cycleAnchorU ℚ b *ᵥ (fun j => (z j : ℚ)))
    (fun i => ⟨(cycleAnchorU ℤ b *ᵥ z) i, congrFun (cycleAnchorU_mulVec_intCast b z) i⟩)
    (by simpa only [Matrix.mulVec_mulVec, cycleAnchorH] using hz)
  have hu : IsUnit (cycleAnchorU ℚ b) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by simp)
  have hz' : (fun j => (z j : ℚ)) = 0 :=
    Matrix.mulVec_injective_of_isUnit hu (by simpa only [Matrix.mulVec_zero] using h)
  funext i
  have hi : (z i : ℚ) = 0 := congrFun hz' i
  exact_mod_cast hi

/-- The rational odd-cycle cube gadget, with height `3/2` and anchor zero. -/
noncomputable def oddCycleGadget (b : ℕ) (hb : 3 ≤ b) (hodd : Odd b) :
    CubeGadget (Fin b) := by
  letI : NeZero b := ⟨by omega⟩
  exact {
    H := cycleAnchorH b
    anchor := 0
    height := 3 / 2
    height_pos := by norm_num
    det_pos := by rw [det_cycleAnchorH hb hodd]; positivity
    sum_mulVec := sum_cycleAnchorH_mulVec b
    strip := cycleAnchorH_strip b
    admissible := cycleAnchorH_admissible hb hodd
  }

@[simp] theorem oddCycleGadget_H (b : ℕ) (hb : 3 ≤ b) (hodd : Odd b) :
    (oddCycleGadget b hb hodd).H = cycleAnchorH b := rfl

@[simp] theorem oddCycleGadget_anchor (b : ℕ) (hb : 3 ≤ b) (hodd : Odd b) :
    (oddCycleGadget b hb hodd).anchor = ⟨0, by omega⟩ := rfl

@[simp] theorem oddCycleGadget_height (b : ℕ) (hb : 3 ≤ b) (hodd : Odd b) :
    (oddCycleGadget b hb hodd).height = (3 / 2 : ℚ) := rfl

-- Simplify the determinant before simplifying the `H` projection.
@[simp↓] theorem oddCycleGadget_det (b : ℕ) (hb : 3 ≤ b) (hodd : Odd b) :
    (oddCycleGadget b hb hodd).H.det = 1 + (1 / 2 : ℚ) ^ b :=
  det_cycleAnchorH hb hodd

end ErdosCounter
