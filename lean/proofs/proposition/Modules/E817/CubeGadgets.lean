import E817.Lattice
import E817.OddCycle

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

namespace ErdosCounter
namespace CubeGadget

open Finset Matrix

universe u v

variable {I : Type u} {J : Type v}
variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Independent copies of the child matrix, indexed with the block first. -/
def childMatrix (F : CubeGadget J) : Matrix (I × J) (I × J) ℚ :=
  fun r c => if r.1 = c.1 then F.H r.2 c.2 else 0

/-- The outer matrix on anchor coordinates, and the identity on all others. -/
def anchorMatrix (G : CubeGadget I) (a : J) : Matrix (I × J) (I × J) ℚ :=
  fun r c => if c.2 = a then (if r.2 = a then G.H r.1 c.1 else 0)
    else if r = c then 1 else 0

/-- The matrix of the composed gadget. Multiplication is in the order in which
vectors are transformed: outer anchors first, then independent children. -/
def composeMatrix (G : CubeGadget I) (F : CubeGadget J) :
    Matrix (I × J) (I × J) ℚ :=
  childMatrix F * anchorMatrix G F.anchor

omit [Fintype I] in
/-- The child factor is a reindexed block diagonal matrix. -/
theorem childMatrix_eq_reindex (F : CubeGadget J) :
    (childMatrix F : Matrix (I × J) (I × J) ℚ) =
      Matrix.reindex (Equiv.prodComm J I) (Equiv.prodComm J I)
        (Matrix.blockDiagonal (fun _ : I => F.H)) := by
  rfl

@[simp] theorem det_childMatrix (F : CubeGadget J) :
    (childMatrix F : Matrix (I × J) (I × J) ℚ).det = F.H.det ^ Fintype.card I := by
  rw [childMatrix_eq_reindex, Matrix.det_reindex_self, Matrix.det_blockDiagonal]
  simp

/-- Split the coordinates into all child anchors and the remaining coordinates. -/
def anchorSplit (a : J) : (I ⊕ (I × {j : J // j ≠ a})) ≃ (I × J) where
  toFun := Sum.elim (fun p => (p, a)) (fun r => (r.1, r.2.1))
  invFun := fun r => if h : r.2 = a then Sum.inl r.1 else Sum.inr (r.1, ⟨r.2, h⟩)
  left_inv := by
    intro r
    rcases r with p | ⟨p, k, hk⟩
    · simp
    · simp [hk]
  right_inv := by
    rintro ⟨p, k⟩
    by_cases h : k = a
    · simp [h]
    · simp [h]

omit [Fintype J] in
/-- In the split coordinates the embedded outer matrix is `diag(G.H, 1)`. -/
theorem anchorMatrix_submatrix (G : CubeGadget I) (a : J) :
    (anchorMatrix G a).submatrix (anchorSplit (I := I) a) (anchorSplit (I := I) a) =
      Matrix.fromBlocks G.H 0 0 (1 : Matrix (I × {j : J // j ≠ a})
        (I × {j : J // j ≠ a}) ℚ) := by
  ext r c
  rcases r with p | ⟨p, k, hk⟩ <;> rcases c with q | ⟨q, l, hl⟩
  · simp [Matrix.submatrix, anchorSplit, anchorMatrix]
  · simp [Matrix.submatrix, anchorSplit, anchorMatrix, hl, Ne.symm hl, Prod.mk.injEq]
  · simp [Matrix.submatrix, anchorSplit, anchorMatrix, hk]
  · simp [Matrix.submatrix, anchorSplit, anchorMatrix, hl, Matrix.one_apply,
      Prod.mk.injEq, Subtype.mk.injEq]

@[simp] theorem det_anchorMatrix (G : CubeGadget I) (a : J) :
    (anchorMatrix G a).det = G.H.det := by
  rw [← Matrix.det_submatrix_equiv_self (anchorSplit (I := I) a),
    anchorMatrix_submatrix, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

/-- Determinant factorization for composition. -/
@[simp] theorem det_composeMatrix (G : CubeGadget I) (F : CubeGadget J) :
    (composeMatrix G F).det = G.H.det * F.H.det ^ Fintype.card I := by
  rw [composeMatrix, Matrix.det_mul, det_childMatrix, det_anchorMatrix, mul_comm]

/-- The child factor acts independently on each block. -/
theorem childMatrix_mulVec (F : CubeGadget J) (x : I × J → ℚ) (p : I) (k : J) :
    (childMatrix F *ᵥ x) (p, k) = (F.H *ᵥ (fun l => x (p, l))) k := by
  simp [Matrix.mulVec, dotProduct, childMatrix, Fintype.sum_prod_type, ite_mul]

/-- The embedded outer factor only changes child anchors. -/
theorem anchorMatrix_mulVec (G : CubeGadget I) (a : J) (x : I × J → ℚ)
    (p : I) (k : J) :
    (anchorMatrix G a *ᵥ x) (p, k) =
      if k = a then (G.H *ᵥ (fun q => x (q, a))) p else x (p, k) := by
  by_cases hk : k = a
  · subst k
    have hrow : anchorMatrix G a (p, a) =
        (fun c : I × J => if c.2 = a then G.H p c.1 else 0) := by
      funext c
      rcases c with ⟨q, l⟩
      by_cases hl : l = a
      · simp [anchorMatrix, hl]
      · simp [anchorMatrix, hl, Ne.symm hl, Prod.mk.injEq]
    change (∑ c, anchorMatrix G a (p, a) c * x c) = _
    rw [hrow]
    simp [Fintype.sum_prod_type, ite_mul, Matrix.mulVec, dotProduct]
  · have hrow : anchorMatrix G a (p, k) = (1 : Matrix (I × J) (I × J) ℚ) (p, k) := by
      funext c
      rcases c with ⟨q, l⟩
      by_cases hl : l = a
      · simp [anchorMatrix, hl, hk, Prod.mk.injEq]
      · simp [anchorMatrix, hl, Matrix.one_apply]
    change (∑ c, anchorMatrix G a (p, k) c * x c) = _
    rw [hrow]
    simp only [if_neg hk]
    change ((1 : Matrix (I × J) (I × J) ℚ) *ᵥ x) (p, k) = x (p, k)
    exact congrFun (Matrix.one_mulVec x) (p, k)

/-- Input to child `p` after applying the outer matrix to all anchors. -/
def childInput (G : CubeGadget I) (F : CubeGadget J) (x : I × J → ℚ) (p : I) : J → ℚ :=
  fun k => if k = F.anchor then (G.H *ᵥ (fun q => x (q, F.anchor))) p else x (p, k)

@[simp] theorem childInput_anchor (G : CubeGadget I) (F : CubeGadget J)
    (x : I × J → ℚ) (p : I) :
    childInput G F x p F.anchor = (G.H *ᵥ (fun q => x (q, F.anchor))) p := by
  simp [childInput]

@[simp] theorem childInput_of_ne (G : CubeGadget I) (F : CubeGadget J)
    (x : I × J → ℚ) (p : I) {k : J} (hk : k ≠ F.anchor) :
    childInput G F x p k = x (p, k) := by
  simp [childInput, hk]

/-- The composed image in each block is precisely the child image. -/
theorem composeMatrix_mulVec (G : CubeGadget I) (F : CubeGadget J)
    (x : I × J → ℚ) (p : I) (k : J) :
    (composeMatrix G F *ᵥ x) (p, k) = (F.H *ᵥ childInput G F x p) k := by
  rw [composeMatrix, ← Matrix.mulVec_mulVec, childMatrix_mulVec]
  congr 2
  funext l
  exact anchorMatrix_mulVec G F.anchor x p l

/-- Column sums compose by multiplication of the two heights. -/
theorem composeMatrix_sum_mulVec (G : CubeGadget I) (F : CubeGadget J)
    (x : I × J → ℚ) :
    ∑ r, (composeMatrix G F *ᵥ x) r =
      (G.height * F.height) * x (G.anchor, F.anchor) := by
  rw [Fintype.sum_prod_type]
  simp_rw [composeMatrix_mulVec, F.sum_mulVec, childInput_anchor]
  rw [← Finset.mul_sum, G.sum_mulVec]
  ring

/-- Short output bounds every intermediate child anchor, even when the original
anchor coordinate is not integral. -/
theorem composeMatrix_child_anchor_lt_one (G : CubeGadget I) (F : CubeGadget J)
    (x : I × J → ℚ)
    (hint : ∀ r, r ≠ (G.anchor, F.anchor) → ∃ z : ℤ, x r = (z : ℚ))
    (hshort : ∀ r, |(composeMatrix G F *ᵥ x) r| < 1) (p : I) :
    |(G.H *ᵥ (fun q => x (q, F.anchor))) p| < 1 := by
  rw [← childInput_anchor G F x p]
  apply F.strip (childInput G F x p)
  · intro k hk
    rw [childInput_of_ne G F x p hk]
    exact hint (p, k) (fun h => hk (congrArg Prod.snd h))
  · intro k
    rw [← composeMatrix_mulVec]
    exact hshort (p, k)

/-- The strip property is preserved by composition. -/
theorem composeMatrix_strip (G : CubeGadget I) (F : CubeGadget J)
    (x : I × J → ℚ)
    (hint : ∀ r, r ≠ (G.anchor, F.anchor) → ∃ z : ℤ, x r = (z : ℚ))
    (hshort : ∀ r, |(composeMatrix G F *ᵥ x) r| < 1) :
    |x (G.anchor, F.anchor)| < 1 := by
  apply G.strip (fun p => x (p, F.anchor))
  · intro p hp
    exact hint (p, F.anchor) (fun h => hp (congrArg Prod.fst h))
  · exact composeMatrix_child_anchor_lt_one G F x hint hshort

/-- Admissibility is preserved by composition: outer admissibility first kills
all anchor inputs, and then child admissibility kills each entire block. -/
theorem composeMatrix_admissible (G : CubeGadget I) (F : CubeGadget J)
    (z : I × J → ℤ)
    (hshort : ∀ r, |(composeMatrix G F *ᵥ (fun s => (z s : ℚ))) r| < 1) : z = 0 := by
  have hanchors : (fun p => z (p, F.anchor)) = 0 :=
    G.admissible _ (composeMatrix_child_anchor_lt_one G F (fun r => (z r : ℚ))
      (fun r _ => ⟨z r, rfl⟩) hshort)
  have hzanchor : ∀ p, z (p, F.anchor) = 0 := fun p => congrFun hanchors p
  have hinput (p : I) : childInput G F (fun r => (z r : ℚ)) p =
      (fun k => (z (p, k) : ℚ)) := by
    funext k
    by_cases hk : k = F.anchor
    · subst k
      simp [childInput, hzanchor, Matrix.mulVec, dotProduct]
    · simp [childInput, hk]
  have hblock (p : I) : (fun k => z (p, k)) = 0 := by
    apply F.admissible
    intro k
    have h := hshort (p, k)
    rw [composeMatrix_mulVec, hinput] at h
    exact h
  funext r
  exact congrFun (hblock r.1) r.2

/-- Compose an outer cube gadget with identical child gadgets. -/
def compose (G : CubeGadget I) (F : CubeGadget J) : CubeGadget (I × J) where
  H := composeMatrix G F
  anchor := (G.anchor, F.anchor)
  height := G.height * F.height
  height_pos := mul_pos G.height_pos F.height_pos
  det_pos := by
    rw [det_composeMatrix]
    exact mul_pos G.det_pos (pow_pos F.det_pos _)
  sum_mulVec := composeMatrix_sum_mulVec G F
  strip := composeMatrix_strip G F
  admissible := composeMatrix_admissible G F

@[simp] theorem compose_H (G : CubeGadget I) (F : CubeGadget J) :
    (G.compose F).H = composeMatrix G F := rfl

@[simp] theorem compose_anchor (G : CubeGadget I) (F : CubeGadget J) :
    (G.compose F).anchor = (G.anchor, F.anchor) := rfl

@[simp] theorem compose_height (G : CubeGadget I) (F : CubeGadget J) :
    (G.compose F).height = G.height * F.height := rfl

@[simp↓] theorem compose_det (G : CubeGadget I) (F : CubeGadget J) :
    (G.compose F).H.det = G.H.det * F.H.det ^ Fintype.card I :=
  det_composeMatrix G F

omit [DecidableEq J] in
/-- Reindexing a matrix transports its action on coordinate vectors. -/
theorem reindexMatrix_mulVec (G : CubeGadget I) (e : I ≃ J) (x : J → ℚ) :
    Matrix.reindex e e G.H *ᵥ x = (G.H *ᵥ (x ∘ e)) ∘ e.symm :=
  Matrix.submatrix_mulVec_equiv G.H x e.symm e.symm

/-- Transport a cube gadget through an arbitrary bijection of coordinates. -/
def reindex (G : CubeGadget I) (e : I ≃ J) : CubeGadget J where
  H := Matrix.reindex e e G.H
  anchor := e G.anchor
  height := G.height
  height_pos := G.height_pos
  det_pos := by rw [Matrix.det_reindex_self]; exact G.det_pos
  sum_mulVec := by
    intro x
    rw [reindexMatrix_mulVec]
    change (∑ j, (G.H *ᵥ (x ∘ e)) (e.symm j)) = _
    rw [Equiv.sum_comp]
    exact G.sum_mulVec (x ∘ e)
  strip := by
    intro x hint hshort
    apply G.strip (x ∘ e)
    · intro i hi
      exact hint (e i) (fun h => hi (e.injective h))
    · intro i
      have h := hshort (e i)
      rw [reindexMatrix_mulVec] at h
      simpa only [Function.comp_def, Equiv.symm_apply_apply] using h
  admissible := by
    intro z hshort
    have hzero : (fun i => z (e i)) = 0 := by
      apply G.admissible
      intro i
      have h := hshort (e i)
      rw [reindexMatrix_mulVec] at h
      simpa only [Function.comp_def, Equiv.symm_apply_apply] using h
    funext j
    simpa only [Pi.zero_apply, Equiv.apply_symm_apply] using congrFun hzero (e.symm j)

@[simp] theorem reindex_H (G : CubeGadget I) (e : I ≃ J) :
    (G.reindex e).H = Matrix.reindex e e G.H := rfl

@[simp] theorem reindex_anchor (G : CubeGadget I) (e : I ≃ J) :
    (G.reindex e).anchor = e G.anchor := rfl

@[simp] theorem reindex_height (G : CubeGadget I) (e : I ≃ J) :
    (G.reindex e).height = G.height := rfl

@[simp↓] theorem reindex_det (G : CubeGadget I) (e : I ≃ J) :
    (G.reindex e).H.det = G.H.det := Matrix.det_reindex_self e G.H

/-- The one-coordinate leaf gadget. -/
def leaf : CubeGadget PUnit.{u + 1} where
  H := 1
  anchor := PUnit.unit
  height := 1
  height_pos := by norm_num
  det_pos := by simp
  sum_mulVec := by intro x; simp
  strip := by
    intro x _ hshort
    simpa using hshort PUnit.unit
  admissible := by
    intro z hshort
    funext i
    have h : |(z i : ℚ)| < 1 := by simpa using hshort i
    have hz : |z i| < (1 : ℤ) := by exact_mod_cast h
    exact Int.abs_lt_one_iff.mp hz

@[simp] theorem leaf_H : leaf.H = (1 : Matrix PUnit.{u + 1} PUnit ℚ) := rfl

@[simp] theorem leaf_anchor : leaf.anchor = PUnit.unit.{u + 1} := rfl

@[simp] theorem leaf_height : leaf.{u}.height = 1 := rfl

@[simp] theorem leaf_det : leaf.{u}.H.det = 1 := Matrix.det_one

/-- Leaves of a depth-`k` regular tree. At depth zero there is a single leaf. -/
def IterIndex (I : Type u) : ℕ → Type u
  | 0 => PUnit
  | k + 1 => I × IterIndex I k

/-- Exported finite enumeration of the recursive index family. -/
instance instFintypeIterIndex : (k : ℕ) → Fintype (IterIndex I k)
  | 0 => inferInstanceAs (Fintype PUnit)
  | k + 1 => @instFintypeProd I (IterIndex I k) _ (instFintypeIterIndex k)

/-- Exported decidable equality on the recursive index family. -/
instance instDecidableEqIterIndex : (k : ℕ) → DecidableEq (IterIndex I k)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | k + 1 => @instDecidableEqProd I (IterIndex I k) _ (instDecidableEqIterIndex k)

omit [DecidableEq I] in
/-- The number of leaves is the branching number raised to the depth. -/
@[simp] theorem card_iterIndex (k : ℕ) :
    Fintype.card (IterIndex I k) = Fintype.card I ^ k := by
  induction k with
  | zero =>
      change Fintype.card PUnit.{u + 1} = 1
      exact Fintype.card_punit
  | succ k ih =>
    change Fintype.card (I × IterIndex I k) = Fintype.card I ^ (k + 1)
    rw [Fintype.card_prod, ih, pow_succ']

/-- Iterate the same outer gadget, starting from the one-point leaf. -/
def iterate (G : CubeGadget I) : (k : ℕ) → CubeGadget (IterIndex I k)
  | 0 => leaf
  | k + 1 => G.compose (iterate G k)

@[simp] theorem iterate_zero (G : CubeGadget I) : G.iterate 0 = leaf := rfl

@[simp] theorem iterate_succ (G : CubeGadget I) (k : ℕ) :
    G.iterate (k + 1) = G.compose (G.iterate k) := rfl

/-- Heights multiply along a root-to-leaf path. -/
@[simp] theorem iterate_height (G : CubeGadget I) (k : ℕ) :
    (G.iterate k).height = G.height ^ k := by
  induction k with
  | zero => simp
  | succ k ih => simp [ih, pow_succ']

/-- The determinant exponent counts all internal vertices of the tree. -/
@[simp↓] theorem iterate_det (G : CubeGadget I) (k : ℕ) :
    (G.iterate k).H.det = G.H.det ^ cycleDetExponent (Fintype.card I) k := by
  induction k with
  | zero =>
      rw [iterate_zero, cycleDetExponent_zero, pow_zero]
      exact leaf_det
  | succ k ih =>
      change (G.compose (G.iterate k)).H.det =
        G.H.det ^ cycleDetExponent (Fintype.card I) (k + 1)
      rw [compose_det, ih, cycleDetExponent_succ_mul, pow_add, pow_one,
        mul_comm (Fintype.card I) (cycleDetExponent (Fintype.card I) k), pow_mul]

/-- A version with an explicitly supplied branching cardinality. This fixes the
`Fin` index at construction time, avoiding transport of dependent gadget fields.
For `G : CubeGadget (Fin b)`, supply `Fintype.card_fin b`. -/
noncomputable def iterateFinOfCardEq (G : CubeGadget I) {b : ℕ}
    (hcard : Fintype.card I = b) (k : ℕ) : CubeGadget (Fin (b ^ k)) :=
  (G.iterate k).reindex (Fintype.equivFinOfCardEq (by rw [card_iterIndex, hcard]))

@[simp] theorem iterateFinOfCardEq_height (G : CubeGadget I) {b : ℕ}
    (hcard : Fintype.card I = b) (k : ℕ) :
    (G.iterateFinOfCardEq hcard k).height = G.height ^ k := by
  simp [iterateFinOfCardEq]

@[simp↓] theorem iterateFinOfCardEq_det (G : CubeGadget I) {b : ℕ}
    (hcard : Fintype.card I = b) (k : ℕ) :
    (G.iterateFinOfCardEq hcard k).H.det = G.H.det ^ cycleDetExponent b k := by
  simp [iterateFinOfCardEq, hcard]

theorem iterateFinOfCardEq_det_sum (G : CubeGadget I) {b : ℕ}
    (hcard : Fintype.card I = b) (k : ℕ) :
    (G.iterateFinOfCardEq hcard k).H.det =
      G.H.det ^ (∑ j ∈ Finset.range k, b ^ j) := by
  simpa only [cycleDetExponent] using iterateFinOfCardEq_det G hcard k

/-- The explicit-cardinality existential API. In particular, cycle gadgets give
an output indexed by exactly `Fin (b ^ k)`. -/
theorem exists_iterate_fin_of_card_eq (G : CubeGadget I) {b : ℕ}
    (hcard : Fintype.card I = b) (k : ℕ) :
    ∃ F : CubeGadget (Fin (b ^ k)), F.height = G.height ^ k ∧
      F.H.det = G.H.det ^ (∑ j ∈ Finset.range k, b ^ j) :=
  ⟨G.iterateFinOfCardEq hcard k, iterateFinOfCardEq_height G hcard k,
    iterateFinOfCardEq_det_sum G hcard k⟩

end CubeGadget
end ErdosCounter

namespace ErdosCounter

open Matrix Finset

/-- The shear with identity top block preserves determinants. -/
private theorem gadgetMinor_det_shear {r : ℕ} :
    (snfShear (1 : Matrix (Fin r) (Fin r) ℚ)).det = 1 := by
  rw [Matrix.det_succ_column _ (Fin.last r), Fin.sum_univ_castSucc]
  simp [snfShear, Fin.succAbove_last, Matrix.submatrix, pow_add]
  change (-1 : ℚ) ^ r * (-1) ^ r * (1 : Matrix (Fin r) (Fin r) ℚ).det = 1
  simp [← mul_pow]

/-- Summing the rows isolates the anchor entry and factors off the height. -/
theorem gadgetMinor_det_mul_height {r : ℕ}
    (H : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) (h : ℚ)
    (hsum : ∀ x : Fin (r + 1) → ℚ, ∑ i, (H *ᵥ x) i = h * x (Fin.last r)) :
    H.det = (H.submatrix Fin.castSucc Fin.castSucc).det * h := by
  let S := snfShear (1 : Matrix (Fin r) (Fin r) ℚ)
  have hcol (j : Fin (r + 1)) : ∑ i, H i j = if j = Fin.last r then h else 0 := by
    have hx := hsum (fun k => if k = j then 1 else 0)
    simpa [Matrix.mulVec, dotProduct, mul_ite, eq_comm] using hx
  have hcol_apply (i j : Fin (r + 1)) :
      (S * H) i j = (S *ᵥ (fun k : Fin (r + 1) => H k j)) i := by
    rw [Matrix.mul_apply, Matrix.mulVec_apply_eq_sum]
  have htop (i : Fin r) (j : Fin (r + 1)) : (S * H) i.castSucc j = H i.castSucc j := by
    rw [hcol_apply]
    change (snfShear (1 : Matrix (Fin r) (Fin r) ℚ) *ᵥ
      (fun k : Fin (r + 1) => H k j)) i.castSucc = H i.castSucc j
    rw [snfShear_mulVec, Fin.snoc_castSucc]
    exact congrFun (Matrix.one_mulVec (fun k : Fin r => H k.castSucc j)) i
  have hlast (j : Fin (r + 1)) :
      (S * H) (Fin.last r) j = if j = Fin.last r then h else 0 := by
    rw [hcol_apply]
    change (snfShear (1 : Matrix (Fin r) (Fin r) ℚ) *ᵥ
      (fun k : Fin (r + 1) => H k j)) (Fin.last r) = _
    rw [snfShear_mulVec, Fin.snoc_last]
    exact hcol j
  have hminor : (S * H).submatrix Fin.castSucc Fin.castSucc =
      H.submatrix Fin.castSucc Fin.castSucc := by
    ext i j
    exact htop i j.castSucc
  have hsign : (-1 : ℚ) ^ (r + r) = 1 := (show Even (r + r) from ⟨r, rfl⟩).neg_one_pow
  calc
    H.det = (S * H).det := by
      rw [Matrix.det_mul, gadgetMinor_det_shear, one_mul]
    _ = (H.submatrix Fin.castSucc Fin.castSucc).det * h := by
      rw [Matrix.det_succ_row _ (Fin.last r), Fin.sum_univ_castSucc]
      simp [hlast, Fin.succAbove_last, hminor, hsign, mul_comm]

/-- A zero anchor input produces the zero-sum lift of the top minor's output. -/
theorem gadgetMinor_mulVec_snoc {r : ℕ}
    (H : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) (h : ℚ)
    (hsum : ∀ x : Fin (r + 1) → ℚ, ∑ i, (H *ᵥ x) i = h * x (Fin.last r))
    (x : Fin r → ℚ) :
    H *ᵥ Fin.snoc x 0 =
      Fin.snoc ((H.submatrix Fin.castSucc Fin.castSucc) *ᵥ x)
        (-∑ i, ((H.submatrix Fin.castSucc Fin.castSucc) *ᵥ x) i) := by
  have htop (i : Fin r) : (H *ᵥ Fin.snoc x 0) i.castSucc =
      ((H.submatrix Fin.castSucc Fin.castSucc) *ᵥ x) i := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc]
  have htotal := hsum (Fin.snoc x 0)
  simp only [Fin.sum_univ_castSucc, htop, Fin.snoc_last, mul_zero] at htotal
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]
    linarith
  · simpa only [Fin.snoc_castSucc] using htop j

/-- Anchor-last minor extraction, stated without the unused strip hypothesis. -/
theorem gadget_minor_of_sum_mulVec {r : ℕ}
    (H : Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ) (h : ℚ)
    (hh : 0 < h) (hdet : 0 < H.det)
    (hsum : ∀ x : Fin (r + 1) → ℚ, ∑ i, (H *ᵥ x) i = h * x (Fin.last r))
    (hadm : ∀ z : Fin (r + 1) → ℤ,
      (∀ i, |(H *ᵥ (fun j => (z j : ℚ))) i| < 1) → z = 0) :
    let B := H.submatrix Fin.castSucc Fin.castSucc
    B.det ≠ 0 ∧ CubeAdmissible B ∧ |(B.det : ℝ)| = (H.det : ℝ) / (h : ℝ) := by
  let B := H.submatrix Fin.castSucc Fin.castSucc
  change B.det ≠ 0 ∧ CubeAdmissible B ∧ |(B.det : ℝ)| = (H.det : ℝ) / (h : ℝ)
  have hfactor : H.det = B.det * h := gadgetMinor_det_mul_height H h hsum
  have hBpos : 0 < B.det := (mul_pos_iff_of_pos_right hh).mp (hfactor ▸ hdet)
  refine ⟨ne_of_gt hBpos, ?_, ?_⟩
  · intro z hz htotal
    have hcast : (fun i => ((Fin.snoc z 0 : Fin (r + 1) → ℤ) i : ℚ)) =
        Fin.snoc (fun j => (z j : ℚ)) 0 := by
      simpa only [Function.comp_def, Int.cast_zero] using
        Fin.comp_snoc (fun t : ℤ => (t : ℚ)) z 0
    have hzero := hadm (Fin.snoc z 0) (by
      rw [hcast, gadgetMinor_mulVec_snoc H h hsum]
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [B, Matrix.mulVec, dotProduct, abs_neg] using htotal
      · simpa [B, Matrix.mulVec, dotProduct] using hz j)
    funext j
    simpa using congrFun hzero j.castSucc
  · have hBposR : (0 : ℝ) < (B.det : ℝ) := by exact_mod_cast hBpos
    have hhR : (h : ℝ) ≠ 0 := by exact_mod_cast hh.ne'
    rw [abs_of_pos hBposR]
    apply (eq_div_iff hhR).mpr
    exact_mod_cast hfactor.symm

/-- Every cube gadget with at least two coordinates has a positive-dimensional
nonsingular cube-admissible minor whose determinant is its determinant/height
ratio.  The index type and the location of the anchor are arbitrary. -/
theorem exists_gadget_minor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : CubeGadget ι) (hcard : 2 ≤ Fintype.card ι) :
    ∃ r : ℕ, 0 < r ∧ ∃ B : Matrix (Fin r) (Fin r) ℚ,
      B.det ≠ 0 ∧ CubeAdmissible B ∧
        |(B.det : ℝ)| = (G.H.det : ℝ) / (G.height : ℝ) := by
  classical
  let r := Fintype.card ι - 1
  have hr : 0 < r := by dsimp [r]; omega
  have hcardeq : Fintype.card ι = r + 1 := by dsimp [r]; omega
  let f : ι ≃ Fin (r + 1) := Fintype.equivFinOfCardEq hcardeq
  let e : Fin (r + 1) ≃ ι := (Equiv.swap (Fin.last r) (f G.anchor)).trans f.symm
  have he : e (Fin.last r) = G.anchor := by simp [e]
  let H := G.H.submatrix e e
  have hdet : H.det = G.H.det := Matrix.det_submatrix_equiv_self e G.H
  have hsum (x : Fin (r + 1) → ℚ) :
      ∑ i, (H *ᵥ x) i = G.height * x (Fin.last r) := by
    dsimp only [H]
    rw [Matrix.submatrix_mulVec_equiv]
    change (∑ i, (G.H *ᵥ (x ∘ e.symm)) (e i)) = _
    rw [e.sum_comp, G.sum_mulVec, Function.comp_apply, ← he, e.symm_apply_apply]
  have hadm (z : Fin (r + 1) → ℤ)
      (hz : ∀ i, |(H *ᵥ (fun j => (z j : ℚ))) i| < 1) : z = 0 := by
    have hzero := G.admissible (z ∘ e.symm) (by
      intro i
      have hi := hz (e.symm i)
      dsimp only [H] at hi
      rw [Matrix.submatrix_mulVec_equiv] at hi
      simpa only [Function.comp_def, e.apply_symm_apply] using hi)
    funext i
    simpa using congrFun hzero (e i)
  refine ⟨r, hr, H.submatrix Fin.castSucc Fin.castSucc, ?_⟩
  simpa only [hdet] using
    gadget_minor_of_sum_mulVec H G.height G.height_pos (hdet.symm ▸ G.det_pos) hsum hadm

end ErdosCounter
