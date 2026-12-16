import Mathlib

/-
Adapted for Lean4Human 6299 from Simone Costa, A negative answer to the
Erdős–Sárközy question, Lean certificate deposited at Zenodo.
https://doi.org/10.5281/zenodo.22638810
Costa's material is credited under CC BY 4.0.
https://creativecommons.org/licenses/by/4.0/

Astra material from tadamcz/erdos1, Erdos1/Resolutions/Erdos1_219usd_38h.lean.
Copyright 2026 Tom Adamczewski / Epoch AI.
The Lean proofs were produced by a pre-release version of GPT-6 Astra (OpenAI) running in that benchmark.
The FrontierMath Erdős benchmark was prepared by Tom Adamczewski and
Thomas F. Bloom. The original source in that benchmark is Erdős Problem 1.
https://github.com/tadamcz/erdos1/blob/9a90c227a67ef6a303c174242eab4f1a37e78b12/NOTICE
Licensed under Apache License 2.0. A copy is in the repository's LICENSE.
https://www.apache.org/licenses/LICENSE-2.0

Changes for this adaptation include splitting the source into modules,
selecting the dependencies of the qualitative bound, and expanding
several interfaces explicitly for the frozen environment.
-/

open Filter
open scoped BigOperators Topology Real

namespace ErdosCounter

open Matrix Module

/-- A nonsingular integral matrix has injective action on integral vectors. -/
theorem integer_mulVec_injective {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) : Function.Injective A.mulVec := by
  intro x y hxy
  have hz : A *ᵥ (x - y) = 0 := by simp [Matrix.mulVec_sub, hxy]
  have hzero : x - y = 0 := by
    by_contra hne
    exact hA (Matrix.exists_mulVec_eq_zero_iff.mp ⟨x - y, hne, hz⟩)
  exact sub_eq_zero.mp hzero

/-- Matrix form of the full-rank Smith normal form. The factors on the left
and right are integral changes of basis. No divisibility ordering is needed. -/
theorem integer_diagonalization {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) :
    ∃ (P W : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℤ),
      IsUnit P.det ∧ IsUnit W.det ∧ (∀ i, s i ≠ 0) ∧
      A * W = P * Matrix.diagonal s := by
  classical
  let f := A.mulVecLin
  have hf : Function.Injective f := by
    change Function.Injective A.mulVec
    exact integer_mulVec_injective A hA
  let e := LinearEquiv.ofInjective f hf
  let b := Pi.basisFun ℤ (Fin n)
  obtain ⟨bM, s, bN, hs⟩ :=
    (LinearMap.range f).exists_smith_normal_form_of_rank_eq b
      (LinearMap.finrank_range_of_inj hf)
  let bW := bN.map e.symm
  let P := b.toMatrix bM
  let W := b.toMatrix bW
  have hP : IsUnit P.det := by
    letI := b.invertibleToMatrix bM
    exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_invertible P)
  have hW : IsUnit W.det := by
    letI := b.invertibleToMatrix bW
    exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_invertible W)
  refine ⟨P, W, s, hP, hW, ?_, ?_⟩
  · intro i hi
    have hz : bN i = 0 := by
      apply Subtype.ext
      simpa [hi] using hs i
    exact bN.ne_zero i hz
  · ext i j
    have he : f (bW j) = (bN j : Fin n → ℤ) := by
      exact LinearEquiv.ofInjective_symm_apply (f := f) (h := hf) (bN j)
    have hj := congrFun (he.trans (hs j)) i
    rw [Matrix.mul_diagonal]
    simpa [P, W, b, Matrix.mul_apply,
      Basis.toMatrix_apply, Pi.basisFun_repr, f, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, mul_comm] using hj

/-- The product of the normal-form coefficients has the same absolute value
as the original integral determinant. -/
theorem diagonalization_abs_det {n : ℕ} {A P W : Matrix (Fin n) (Fin n) ℤ}
    {s : Fin n → ℤ} (hP : IsUnit P.det) (hW : IsUnit W.det)
    (h : A * W = P * Matrix.diagonal s) : |∏ i, s i| = |A.det| := by
  have hd := congrArg Matrix.det h
  simp only [Matrix.det_mul, Matrix.det_diagonal] at hd
  have hab := congrArg abs hd
  simpa [abs_mul, Int.isUnit_iff_abs_eq.mp hP, Int.isUnit_iff_abs_eq.mp hW] using hab.symm


/-- The signs of the normal-form entries can be absorbed into a change of basis. -/
theorem integer_positive_diagonalization {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (hA : A.det ≠ 0) :
    ∃ (P W : Matrix (Fin n) (Fin n) ℤ) (s : Fin n → ℤ),
      IsUnit P.det ∧ IsUnit W.det ∧ (∀ i, 0 < s i) ∧
      A * W = P * Matrix.diagonal s := by
  classical
  obtain ⟨P, W, s, hP, hW, hs, h⟩ := integer_diagonalization A hA
  let T := Matrix.diagonal (fun i => (s i).sign)
  have hT : IsUnit T.det := by
    apply Int.isUnit_iff_abs_eq.mpr
    simp only [T, Matrix.det_diagonal, Finset.abs_prod]
    simp [Int.abs_sign_of_ne_zero, hs]
  refine ⟨P, W * T, fun i => |s i|, hP, ?_, ?_, ?_⟩
  · rw [Matrix.det_mul]
    exact hW.mul hT
  · exact fun i => abs_pos.mpr (hs i)
  · dsimp only [T]
    rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 2
    funext i
    simp

/-- A positive common denominator for any finite rational matrix. -/
theorem rational_matrix_integer_multiple {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) :
    ∃ (D : ℕ) (A : Matrix (Fin n) (Fin n) ℤ),
      0 < D ∧ ∀ i j, (A i j : ℚ) = (D : ℚ) * B i j := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors ℤ) (fun p : Fin n × Fin n => B p.1 p.2)
  have hd0 : (d : ℤ) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp d.property
  have hdpos : 0 < (d : ℤ) ^ 2 := sq_pos_of_ne_zero hd0
  choose a ha using hd
  refine ⟨((d : ℤ) ^ 2).toNat, fun i j => (d : ℤ) * a (i,j), ?_, ?_⟩
  · omega
  · intro i j
    have hc : (((d : ℤ) ^ 2).toNat : ℚ) = ((d : ℤ) : ℚ) ^ 2 := by
      exact_mod_cast Int.toNat_of_nonneg hdpos.le
    rw [Int.cast_mul, hc]
    have he : (a (i,j) : ℚ) = ((d : ℤ) : ℚ) * B i j := by
      simpa [Algebra.smul_def] using ha (i,j)
    rw [he]
    ring

/-- Determinant scaling after clearing denominators. -/
theorem rational_integer_multiple_det {n : ℕ} {B : Matrix (Fin n) (Fin n) ℚ}
    {D : ℕ} {A : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ i j, (A i j : ℚ) = (D : ℚ) * B i j) :
    (A.det : ℚ) = (D : ℚ) ^ n * B.det := by
  have he : A.map (fun z => (z : ℚ)) = (D : ℚ) • B := by
    ext i j
    exact h i j
  rw [Int.cast_det, he, Matrix.det_smul, Fintype.card_fin]

end ErdosCounter

namespace ErdosCounter

open Matrix Finset Filter
open scoped Topology

/-- Prefix products, including the empty prefix. -/
def chainWeights : (n : ℕ) → (Fin n → ℤ) → Fin (n + 1) → ℤ
  | 0, _ => fun _ => 1
  | n + 1, q => Fin.cons 1 (fun i => q 0 * chainWeights n (fun j => q j.succ) i)

@[simp] theorem chainWeights_zero (n : ℕ) (q : Fin n → ℤ) :
    chainWeights n q 0 = 1 := by
  cases n <;> simp [chainWeights]

@[simp] theorem chainWeights_last (n : ℕ) (q : Fin n → ℤ) :
    chainWeights n q (Fin.last n) = ∏ j, q j := by
  induction n with
  | zero => simp [chainWeights]
  | succ n ih => simp [chainWeights, ih, Fin.prod_univ_succ]

/-- Consecutive prefix products satisfy the bidiagonal recurrence. -/
theorem chainWeights_succ (n : ℕ) (q : Fin n → ℤ) (i : Fin n) :
    chainWeights n q i.succ = q i * chainWeights n q i.castSucc := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [chainWeights]
    · simp only [chainWeights, Fin.castSucc_succ, Fin.cons_succ]
      rw [ih]
      ring

/-- Scaling the diagonal scales the `i`th prefix by the `i`th power. -/
theorem chainWeights_scale (n : ℕ) (s : Fin n → ℤ) (t : ℤ) (i : Fin (n + 1)) :
    chainWeights n (fun j => t * s j) i = t ^ i.val * chainWeights n s i := by
  induction n with
  | zero => simp [chainWeights, Fin.eq_zero i]
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [chainWeights]
    · simp only [chainWeights, Fin.cons_succ, Fin.val_succ, ih, pow_succ]
      ring

/-- Append a zero row to a square matrix. -/
def topMatrix {n : ℕ} {R : Type*} [Zero R] (A : Matrix (Fin n) (Fin n) R) :
    Matrix (Fin (n + 1)) (Fin n) R :=
  Matrix.of fun i j => Fin.snoc (α := fun _ => R) (fun k => A k j) 0 i

private theorem topMatrix_apply_last {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (j : Fin n) : topMatrix A (Fin.last n) j = 0 := by
  simp only [topMatrix, Matrix.of_apply, Fin.snoc_last]

private theorem topMatrix_apply_castSucc {n : ℕ} {R : Type*} [Zero R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) : topMatrix A i.castSucc j = A i j := by
  simp only [topMatrix, Matrix.of_apply, Fin.snoc_castSucc]

/-- The shift with ones immediately below the diagonal. -/
def chainShift (n : ℕ) : Matrix (Fin (n + 1)) (Fin n) ℤ :=
  Matrix.of fun i j =>
    Fin.cons (α := fun _ => ℤ) 0 (fun k => (1 : Matrix (Fin n) (Fin n) ℤ) k j) i

private theorem chainShift_apply_zero {n : ℕ} (j : Fin n) : chainShift n 0 j = 0 := by
  simp only [chainShift, Matrix.of_apply, Fin.cons_zero]

private theorem chainShift_apply_succ {n : ℕ} (i j : Fin n) :
    chainShift n i.succ j = (1 : Matrix (Fin n) (Fin n) ℤ) i j := by
  simp only [chainShift, Matrix.of_apply, Fin.cons_succ]

/-- The bidiagonal primitive perturbation. -/
def chainMatrix {n : ℕ} (q : Fin n → ℤ) : Matrix (Fin (n + 1)) (Fin n) ℤ :=
  topMatrix (Matrix.diagonal q) - chainShift n

@[simp] theorem topMatrix_mulVec {n : ℕ} {R : Type*} [NonUnitalNonAssocSemiring R]
    (A : Matrix (Fin n) (Fin n) R) (z : Fin n → R) :
    topMatrix A *ᵥ z = Fin.snoc (A *ᵥ z) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Matrix.mulVec_apply_eq_sum, topMatrix_apply_last, Fin.snoc_last,
      zero_mul, Finset.sum_const_zero]
  · simp only [Matrix.mulVec_apply_eq_sum, topMatrix_apply_castSucc, Fin.snoc_castSucc]

@[simp] theorem chainShift_mulVec (n : ℕ) (z : Fin n → ℤ) :
    chainShift n *ᵥ z = Fin.cons 0 z := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Matrix.mulVec_apply_eq_sum, chainShift_apply_zero, Fin.cons_zero,
      zero_mul, Finset.sum_const_zero]
  · calc
      (chainShift n *ᵥ z) j.succ = ((1 : Matrix (Fin n) (Fin n) ℤ) *ᵥ z) j := by
        simp only [Matrix.mulVec_apply_eq_sum, chainShift_apply_succ]
      _ = z j := congrFun (Matrix.one_mulVec z) j
      _ = (Fin.cons (0 : ℤ) z : Fin (n + 1) → ℤ) j.succ := by
        simp only [Fin.cons_succ]

@[simp] theorem chainMatrix_mulVec {n : ℕ} (q z : Fin n → ℤ) :
    chainMatrix q *ᵥ z = Fin.snoc (fun i => q i * z i) 0 - Fin.cons 0 z := by
  simp [chainMatrix, Matrix.sub_mulVec, funext (Matrix.mulVec_diagonal q z)]

/-- Every column of the bidiagonal chain is killed by the prefix products. -/
theorem chainWeights_annihilate {n : ℕ} (q z : Fin n → ℤ) :
    dotProduct (chainWeights n q) (chainMatrix q *ᵥ z) = 0 := by
  rw [chainMatrix_mulVec, dotProduct_sub]
  have h₁ : dotProduct (chainWeights n q) (Fin.snoc (fun i => q i * z i) 0) =
      ∑ i, chainWeights n q i.castSucc * (q i * z i) := by
    simp [dotProduct, Fin.sum_univ_castSucc]
  have h₂ : dotProduct (chainWeights n q) (Fin.cons 0 z) =
      ∑ i, chainWeights n q i.succ * z i := by
    simp [dotProduct, Fin.sum_univ_succ]
  rw [h₁, h₂]
  apply sub_eq_zero.mpr
  apply Finset.sum_congr rfl
  intro i hi
  rw [chainWeights_succ]
  ring

/-- Off-diagonal entries of the extended diagonal vanish. -/
theorem topDiagonal_apply_ne {n : ℕ} (q : Fin n → ℤ) (i : Fin (n + 1))
    (j : Fin n) (hne : i ≠ j.castSucc) : topMatrix (Matrix.diagonal q) i j = 0 := by
  revert hne
  refine Fin.lastCases ?_ (fun k hk => ?_) i
  · intro _
    exact topMatrix_apply_last _ j
  · have hkj : k ≠ j := fun h => hk (congrArg Fin.castSucc h)
    rw [topMatrix_apply_castSucc, Matrix.diagonal_apply_ne q hkj]

/-- Deleting the first row leaves an upper triangular matrix with diagonal `-1`. -/
theorem chainMatrix_tail_unit {n : ℕ} (q : Fin n → ℤ) :
    IsUnit (chainMatrix q |>.submatrix Fin.succ id).det := by
  classical
  let T := (chainMatrix q).submatrix Fin.succ id
  have htri : T.BlockTriangular id := by
    intro i j hij
    have hne : i.succ ≠ j.castSucc := by
      intro he
      have := congrArg Fin.val he
      simp at this
      simp only [id_eq] at hij
      omega
    have hijne : i ≠ j := ne_of_gt hij
    have htop := topDiagonal_apply_ne q i.succ j hne
    change chainMatrix q i.succ j = 0
    simp only [chainMatrix, Matrix.sub_apply, htop, chainShift_apply_succ,
      Matrix.one_apply_ne hijne, sub_zero]
  have hdiag : ∀ i, T i i = -1 := by
    intro i
    have hne : i.succ ≠ i.castSucc := by
      intro he
      have := congrArg Fin.val he
      simp at this
    have htop := topDiagonal_apply_ne q i.succ i hne
    change chainMatrix q i.succ i = -1
    simp only [chainMatrix, Matrix.sub_apply, htop, chainShift_apply_succ,
      Matrix.one_apply_eq, zero_sub]
  change IsUnit T.det
  rw [Matrix.det_of_upperTriangular htri]
  simp_rw [hdiag]
  simpa using (isUnit_neg_one : IsUnit (-1 : ℤ)).pow n

/-- The column lattice of the chain is the *full* integral kernel of its
primitive annihilator, not merely a finite-index sublattice. -/
theorem chainMatrix_saturated {n : ℕ} (q : Fin n → ℤ) (c : Fin (n + 1) → ℤ)
    (hc : dotProduct (chainWeights n q) c = 0) :
    ∃ z : Fin n → ℤ, chainMatrix q *ᵥ z = c := by
  classical
  let T := (chainMatrix q).submatrix Fin.succ id
  have hT : IsUnit T.det := chainMatrix_tail_unit q
  let z := T⁻¹ *ᵥ (fun i => c i.succ)
  have hz : T *ᵥ z = fun i => c i.succ := by
    dsimp [z]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hT, Matrix.one_mulVec]
  have htail : ∀ i : Fin n, (chainMatrix q *ᵥ z) i.succ = c i.succ := by
    intro i
    simpa only [T, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq] using congrFun hz i
  refine ⟨z, ?_⟩
  have hzero : (chainMatrix q *ᵥ z) 0 = c 0 := by
    have h := chainWeights_annihilate q z
    simp only [dotProduct, Fin.sum_univ_succ, chainWeights_zero, one_mul, htail] at h hc
    linarith
  funext i
  exact Fin.cases hzero htail i


/-- Extend a square matrix by appending the negative sum of its rows. -/
def zeroSumLift {n : ℕ} {R : Type*} [AddCommGroup R]
    (A : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin n) R :=
  Matrix.of fun i j => Fin.snoc (α := fun _ => R) (fun k => A k j) (-∑ k, A k j) i

private theorem zeroSumLift_apply_last {n : ℕ} {R : Type*} [AddCommGroup R]
    (A : Matrix (Fin n) (Fin n) R) (j : Fin n) :
    zeroSumLift A (Fin.last n) j = -∑ i, A i j := by
  simp only [zeroSumLift, Matrix.of_apply, Fin.snoc_last]

private theorem zeroSumLift_apply_castSucc {n : ℕ} {R : Type*} [AddCommGroup R]
    (A : Matrix (Fin n) (Fin n) R) (i j : Fin n) :
    zeroSumLift A i.castSucc j = A i j := by
  simp only [zeroSumLift, Matrix.of_apply, Fin.snoc_castSucc]

/-- The integral shear whose last row is all ones. -/
def snfShear {n : ℕ} {R : Type*} [Zero R] [One R]
    (U : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Fin.snoc (fun i => Fin.snoc (U i) 0) (fun _ => 1)

/-- The inverse shear, when `P` is inverse to `U`. -/
def snfUnshear {n : ℕ} {R : Type*} [AddCommGroup R] [One R]
    (P : Matrix (Fin n) (Fin n) R) : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Fin.snoc (fun i => Fin.snoc (P i) 0) (Fin.snoc (fun j => -∑ i, P i j) 1)

theorem zeroSumLift_mulVec {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (z : Fin n → R) :
    zeroSumLift A *ᵥ z = Fin.snoc (A *ᵥ z) (-∑ i, (A *ᵥ z) i) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Matrix.mulVec_apply_eq_sum, zeroSumLift_apply_last, Fin.snoc_last]
    simp_rw [neg_mul, Finset.sum_mul, Finset.sum_neg_distrib]
    exact congrArg Neg.neg (Finset.sum_comm)
  · simp only [Matrix.mulVec_apply_eq_sum, zeroSumLift_apply_castSucc, Fin.snoc_castSucc]

theorem snfShear_mulVec {n : ℕ} {R : Type*} [CommRing R]
    (U : Matrix (Fin n) (Fin n) R) (c : Fin (n + 1) → R) :
    snfShear U *ᵥ c = Fin.snoc (U *ᵥ (fun i => c i.castSucc)) (∑ i, c i) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [snfShear, Matrix.mulVec, dotProduct]
  · simp [snfShear, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

theorem snfUnshear_mulVec {n : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin n) (Fin n) R) (c : Fin (n + 1) → R) :
    snfUnshear P *ᵥ c = Fin.snoc (P *ᵥ (fun i => c i.castSucc))
      (c (Fin.last n) - ∑ i, (P *ᵥ (fun i => c i.castSucc)) i) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [snfUnshear, Matrix.mulVec, dotProduct, Fin.snoc_last,
      Fin.sum_univ_castSucc, Fin.snoc_castSucc, one_mul, neg_mul,
      Finset.sum_neg_distrib, Finset.sum_mul]
    rw [Finset.sum_comm]
    ring
  · simp [snfUnshear, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]

/-- The shear and unshear are inverse integral transformations. -/
theorem snfUnshear_mul_snfShear {n : ℕ} {R : Type*} [CommRing R]
    (P U : Matrix (Fin n) (Fin n) R) (h : P * U = 1) :
    snfUnshear P * snfShear U = 1 := by
  apply Matrix.mulVec_injective
  funext c
  rw [← Matrix.mulVec_mulVec, snfShear_mulVec, snfUnshear_mulVec]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, Matrix.mulVec_mulVec, h,
    Matrix.one_mulVec]
  have hsum : (∑ i, c i) - ∑ i : Fin n, c i.castSucc = c (Fin.last n) := by
    rw [Fin.sum_univ_castSucc]
    ring
  rw [hsum]
  funext i
  exact Fin.lastCases (by simp) (fun j => by simp) i

/-- The unshear sends a zero-extended matrix to the corresponding zero-sum lift. -/
theorem snfUnshear_mul_topMatrix {n : ℕ} {R : Type*} [CommRing R]
    (P A : Matrix (Fin n) (Fin n) R) :
    snfUnshear P * topMatrix A = zeroSumLift (P * A) := by
  apply Matrix.mulVec_injective
  funext z
  rw [← Matrix.mulVec_mulVec, topMatrix_mulVec, snfUnshear_mulVec,
    zeroSumLift_mulVec]
  simp [Matrix.mulVec_mulVec]

/-- Explicit weights of the primitive perturbed relation. -/
def transferWeights {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (s : Fin n → ℤ) (t : ℤ) : Fin (n + 1) → ℤ :=
  (snfShear U).transpose *ᵥ chainWeights n (fun i => t * s i)

theorem transferWeights_castSucc {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (s : Fin n → ℤ) (t : ℤ) (i : Fin n) :
    transferWeights U s t i.castSucc =
      (∑ j, U j i * chainWeights n (fun j => t * s j) j.castSucc) +
        chainWeights n (fun j => t * s j) (Fin.last n) := by
  simp only [transferWeights, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply,
    Fin.sum_univ_castSucc]
  simp only [snfShear, Fin.snoc_castSucc, Fin.snoc_last, one_mul]

theorem transferWeights_last {n : ℕ} (U : Matrix (Fin n) (Fin n) ℤ)
    (s : Fin n → ℤ) (t : ℤ) :
    transferWeights U s t (Fin.last n) =
      chainWeights n (fun j => t * s j) (Fin.last n) := by
  simp only [transferWeights, Matrix.mulVec_apply_eq_sum, Matrix.transpose_apply,
    Fin.sum_univ_castSucc]
  simp only [snfShear, Fin.snoc_castSucc, Fin.snoc_last,
    zero_mul, Finset.sum_const_zero, zero_add, one_mul]

/-- Saturation is preserved by the integral shear. -/
theorem transferWeights_saturated {n : ℕ} (P U : Matrix (Fin n) (Fin n) ℤ)
    (hPU : P * U = 1) (s : Fin n → ℤ) (t : ℤ) (c : Fin (n + 1) → ℤ)
    (hc : dotProduct (transferWeights U s t) c = 0) :
    ∃ z : Fin n → ℤ, (snfUnshear P * chainMatrix (fun i => t * s i)) *ᵥ z = c := by
  have hrel : dotProduct (chainWeights n (fun i => t * s i)) (snfShear U *ᵥ c) = 0 := by
    simpa [transferWeights, Matrix.mulVec_transpose, Matrix.dotProduct_mulVec] using hc
  obtain ⟨z, hz⟩ := chainMatrix_saturated _ _ hrel
  refine ⟨z, ?_⟩
  rw [← Matrix.mulVec_mulVec, hz, Matrix.mulVec_mulVec, snfUnshear_mul_snfShear P U hPU,
    Matrix.one_mulVec]

/-- The perturbation is affine in the scaling parameter, with a fixed integral error. -/
theorem transferMatrix_affine {n : ℕ} (P A W : Matrix (Fin n) (Fin n) ℤ)
    (s : Fin n → ℤ) (h : A * W = P * Matrix.diagonal s) (t : ℤ) :
    snfUnshear P * chainMatrix (fun i => t * s i) =
      t • zeroSumLift (A * W) - snfUnshear P * chainShift n := by
  have htop : topMatrix (Matrix.diagonal (fun i => t * s i)) =
      t • topMatrix (Matrix.diagonal s) := by
    ext i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp only [Matrix.smul_apply, topMatrix_apply_last, smul_zero]
    · simp only [Matrix.smul_apply, topMatrix_apply_castSucc]
      by_cases hkj : k = j <;> simp [Matrix.diagonal_apply, hkj]
  rw [chainMatrix, Matrix.mul_sub, htop, Matrix.mul_smul,
    snfUnshear_mul_topMatrix, ← h]


/-- Any fixed error matrix is bounded relative to an invertible square block.
The additive buffer depends on the block and the dimension. -/
theorem exists_perturbation_buffer {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    (hF : F.det ≠ 0) (E : Matrix (Fin (n + 1)) (Fin n) ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Fin n → ℝ,
      ‖E *ᵥ z‖ ≤ K * ‖zeroSumLift F *ᵥ z‖ := by
  let L : (Fin n → ℝ) →L[ℝ] (Fin (n + 1) → ℝ) :=
    LinearMap.toContinuousLinearMap (E * F⁻¹).mulVecLin
  refine ⟨‖L‖, norm_nonneg _, ?_⟩
  intro z
  have hunit : IsUnit F.det := isUnit_iff_ne_zero.mpr hF
  have hL : L (F *ᵥ z) = E *ᵥ z := by
    change (E * F⁻¹) *ᵥ (F *ᵥ z) = E *ᵥ z
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hunit,
      Matrix.mul_one]
  have hproj : ‖F *ᵥ z‖ ≤ ‖zeroSumLift F *ᵥ z‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    have h := norm_le_pi_norm (zeroSumLift F *ᵥ z) i.castSucc
    simpa [zeroSumLift_mulVec] using h
  calc
    ‖E *ᵥ z‖ = ‖L (F *ᵥ z)‖ := congrArg norm hL.symm
    _ ≤ ‖L‖ * ‖F *ᵥ z‖ := L.le_opNorm _
    _ ≤ ‖L‖ * ‖zeroSumLift F *ᵥ z‖ := mul_le_mul_of_nonneg_left hproj (norm_nonneg _)

/-- The additive-buffer estimate for a fixed perturbation. -/
theorem perturbation_norm_lower {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ)
    (E : Matrix (Fin (n + 1)) (Fin n) ℝ) {K : ℝ}
    (hK : ∀ z : Fin n → ℝ, ‖E *ᵥ z‖ ≤ K * ‖zeroSumLift F *ᵥ z‖)
    (u : ℝ) (hu : 0 ≤ u) (z : Fin n → ℝ) :
    (u - K) * ‖zeroSumLift F *ᵥ z‖ ≤ ‖(u • zeroSumLift F - E) *ᵥ z‖ := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
  have hn : ‖u • (zeroSumLift F *ᵥ z)‖ = u * ‖zeroSumLift F *ᵥ z‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu]
  calc
    (u - K) * ‖zeroSumLift F *ᵥ z‖ =
        ‖u • (zeroSumLift F *ᵥ z)‖ - K * ‖zeroSumLift F *ᵥ z‖ := by rw [hn]; ring
    _ ≤ ‖u • (zeroSumLift F *ᵥ z)‖ - ‖E *ᵥ z‖ := sub_le_sub_left (hK z) _
    _ ≤ ‖u • (zeroSumLift F *ᵥ z) - E *ᵥ z‖ := norm_sub_norm_le _ _

/-- Zero-sum lifting commutes with a change of column basis. -/
theorem zeroSumLift_mul {n : ℕ} {R : Type*} [CommRing R]
    (A W : Matrix (Fin n) (Fin n) R) :
    zeroSumLift (A * W) = zeroSumLift A * W := by
  apply Matrix.mulVec_injective
  funext z
  rw [← Matrix.mulVec_mulVec, zeroSumLift_mulVec, zeroSumLift_mulVec,
    Matrix.mulVec_mulVec]

/-- Zero-sum lifting commutes with scalar multiplication. -/
theorem zeroSumLift_smul {n : ℕ} {R : Type*} [CommRing R]
    (u : R) (A : Matrix (Fin n) (Fin n) R) :
    zeroSumLift (u • A) = u • zeroSumLift A := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [Matrix.smul_apply, zeroSumLift_apply_last, smul_eq_mul]
    rw [← Finset.mul_sum, mul_neg]
  · simp only [Matrix.smul_apply, zeroSumLift_apply_castSucc]

/-- Zero-sum lifting commutes with ring maps. -/
theorem zeroSumLift_map {n : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (A : Matrix (Fin n) (Fin n) R) :
    (zeroSumLift A).map f = zeroSumLift (A.map f) := by
  ext i j
  refine Fin.lastCases ?_ (fun k => ?_) i
  · simp only [Matrix.map_apply, zeroSumLift_apply_last, map_neg, map_sum]
  · simp only [Matrix.map_apply, zeroSumLift_apply_castSucc]

/-- A saturated integer kernel inherits a relation gap from its admissible
leading matrix and an additive perturbation buffer. -/
theorem integer_kernel_no_small_relation {n : ℕ}
    (a : Fin (n + 1) → ℤ) (M : Matrix (Fin (n + 1)) (Fin n) ℤ)
    (hsat : ∀ c : Fin (n + 1) → ℤ, dotProduct a c = 0 → ∃ z, M *ᵥ z = c)
    (F : Matrix (Fin n) (Fin n) ℝ) (E : Matrix (Fin (n + 1)) (Fin n) ℝ)
    (hadm : ∀ z : Fin n → ℤ,
      ‖zeroSumLift F *ᵥ (fun i => (z i : ℝ))‖ < 1 → z = 0)
    (K u : ℝ) (hu : 0 ≤ u)
    (hK : ∀ z : Fin n → ℝ, ‖E *ᵥ z‖ ≤ K * ‖zeroSumLift F *ᵥ z‖)
    (hM : M.map (Int.castRingHom ℝ) = u • zeroSumLift F - E)
    (Q : ℕ) (hQ : 0 < Q) (hscale : (Q : ℝ) + K ≤ u) :
    ∀ c : Fin (n + 1) → ℤ, (∀ i, |c i| < (Q : ℤ)) →
      dotProduct a c = 0 → c = 0 := by
  intro c hc hrel
  obtain ⟨z, hz⟩ := hsat c hrel
  have hcR : ‖(fun i => (c i : ℝ))‖ < (Q : ℝ) := by
    apply (pi_norm_lt_iff (by exact_mod_cast hQ)).mpr
    intro i
    rw [Real.norm_eq_abs]
    exact_mod_cast hc i
  have hcast : (u • zeroSumLift F - E) *ᵥ (fun i => (z i : ℝ)) =
      (fun i => (c i : ℝ)) := by
    rw [← hM]
    funext i
    have hh := (Int.castRingHom ℝ).map_mulVec M z i
    change (M.map (Int.castRingHom ℝ) *ᵥ ((Int.castRingHom ℝ) ∘ z)) i =
      (Int.castRingHom ℝ) (c i)
    simpa only [hz] using hh.symm
  have hlow := perturbation_norm_lower F E hK u hu (fun i => (z i : ℝ))
  rw [hcast] at hlow
  have hgap : (Q : ℝ) * ‖zeroSumLift F *ᵥ (fun i => (z i : ℝ))‖ < (Q : ℝ) := by
    calc
      (Q : ℝ) * ‖zeroSumLift F *ᵥ (fun i => (z i : ℝ))‖ ≤
          (u - K) * ‖zeroSumLift F *ᵥ (fun i => (z i : ℝ))‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ ≤ ‖(fun i => (c i : ℝ))‖ := hlow
      _ < (Q : ℝ) := hcR
  have hzsmall : ‖zeroSumLift F *ᵥ (fun i => (z i : ℝ))‖ < 1 := by
    nlinarith [show (0 : ℝ) < Q by exact_mod_cast hQ]
  have hz0 := hadm z hzsmall
  simpa [hz0] using hz.symm

end ErdosCounter

namespace ErdosCounter

open Matrix Finset Filter
open scoped Topology

/-- The zero-sum lift of `B` has no nonzero integral vector in the open cube. -/
def CubeAdmissible {r : ℕ} (B : Matrix (Fin r) (Fin r) ℚ) : Prop :=
  ∀ z : Fin r → ℤ,
    (∀ i : Fin r, |∑ j, B i j * (z j : ℚ)| < 1) →
    |∑ i, ∑ j, B i j * (z j : ℚ)| < 1 → z = 0

/-- The coordinate and sup-norm formulations of cube admissibility agree. -/
theorem cubeAdmissible_iff_norm {r : ℕ} (B : Matrix (Fin r) (Fin r) ℚ) :
    CubeAdmissible B ↔ ∀ z : Fin r → ℤ,
      ‖zeroSumLift (B.map (fun q => (q : ℝ))) *ᵥ (fun i => (z i : ℝ))‖ < 1 → z = 0 := by
  constructor
  · intro h z hz
    have hc := (pi_norm_lt_iff (show (0 : ℝ) < 1 by norm_num)).mp hz
    apply h z
    · intro i
      have hi := hc i.castSucc
      rw [zeroSumLift_mulVec] at hi
      simp only [Fin.snoc_castSucc, Real.norm_eq_abs,
        Matrix.mulVec, dotProduct, Matrix.map_apply] at hi
      exact_mod_cast hi
    · have hi := hc (Fin.last r)
      rw [zeroSumLift_mulVec] at hi
      simp only [Fin.snoc_last, Real.norm_eq_abs, abs_neg,
        Matrix.mulVec, dotProduct, Matrix.map_apply] at hi
      exact_mod_cast hi
  · intro h z hz hsum
    apply h z
    apply (pi_norm_lt_iff (show (0 : ℝ) < 1 by norm_num)).mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [zeroSumLift_mulVec]
      simp only [Fin.snoc_last, Real.norm_eq_abs, abs_neg,
        Matrix.mulVec, dotProduct, Matrix.map_apply]
      exact_mod_cast hsum
    · rw [zeroSumLift_mulVec]
      simp only [Fin.snoc_castSucc, Real.norm_eq_abs,
        Matrix.mulVec, dotProduct, Matrix.map_apply]
      exact_mod_cast hz j

/-- Integral changes of column basis preserve the cube gap. -/
theorem cubeAdmissible_integral_basis {r : ℕ} {B : Matrix (Fin r) (Fin r) ℚ}
    (hB : CubeAdmissible B) (W : Matrix (Fin r) (Fin r) ℤ) (hW : IsUnit W.det) :
    ∀ z : Fin r → ℤ,
      ‖zeroSumLift (B.map (fun q => (q : ℝ)) * W.map (Int.castRingHom ℝ)) *ᵥ
        (fun i => (z i : ℝ))‖ < 1 → z = 0 := by
  intro z hz
  have hcast : W.map (Int.castRingHom ℝ) *ᵥ (fun i => (z i : ℝ)) =
      fun i => ((W *ᵥ z) i : ℝ) := by
    funext i
    exact ((Int.castRingHom ℝ).map_mulVec W z i).symm
  rw [zeroSumLift_mul, ← Matrix.mulVec_mulVec, hcast] at hz
  have hw0 := (cubeAdmissible_iff_norm B).mp hB (W *ᵥ z) hz
  apply integer_mulVec_injective W hW.ne_zero
  simpa using hw0

/-- Integer-valued version of the relation gap, before eventual positivity is used. -/
def IntegerRelationFree {ι : Type*} [Fintype ι] (a : ι → ℤ) (Q : ℕ) : Prop :=
  ∀ c : ι → ℤ, (∀ i, |c i| < (Q : ℤ)) → (∑ i, a i * c i) = 0 → c = 0

end ErdosCounter
