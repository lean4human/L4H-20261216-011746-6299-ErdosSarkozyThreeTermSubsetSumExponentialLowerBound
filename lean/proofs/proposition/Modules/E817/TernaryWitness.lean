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

namespace ErdosCounter

/-- No bounded integer relation among an indexed family of natural weights. -/
def RelationFree {ι : Type*} [Fintype ι] (a : ι → ℕ) (Q : ℕ) : Prop :=
  ∀ c : ι → ℤ, (∀ i, |c i| < (Q : ℤ)) →
    (∑ i, (a i : ℤ) * c i) = 0 → c = 0

end ErdosCounter

namespace ErdosSarkozy817

noncomputable section

/-! ## Base-three expansion -/

/-- Value of a fixed-length vector of ternary digits. -/
def base3Value {ℓ : ℕ} (δ : Fin ℓ → Fin 3) : ℕ :=
  ∑ j, (δ j).val * 3 ^ j.val

/-- Split a nonempty ternary digit vector into its first digit and its tail. -/
lemma base3Value_succ {ℓ : ℕ} (δ : Fin (ℓ + 1) → Fin 3) :
    base3Value δ =
      (δ 0).val + 3 * base3Value (fun j : Fin ℓ => δ j.succ) := by
  calc
    base3Value δ
        = (δ 0).val +
            ∑ j : Fin ℓ, (δ j.succ).val * 3 ^ j.succ.val := by
              rw [base3Value, Fin.sum_univ_succ]
              simp
    _ = (δ 0).val + 3 * base3Value (fun j : Fin ℓ => δ j.succ) := by
          apply congrArg (fun z : ℕ => (δ 0).val + z)
          rw [base3Value, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          simp [Fin.val_succ, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

/-- A length-`ℓ` ternary digit vector represents an integer below `3^ℓ`. -/
theorem base3Value_lt_pow :
    ∀ (ℓ : ℕ) (δ : Fin ℓ → Fin 3), base3Value δ < 3 ^ ℓ := by
  intro ℓ
  induction ℓ with
  | zero =>
      intro δ
      simp [base3Value]
  | succ ℓ ih =>
      intro δ
      rw [base3Value_succ]
      have hdigit : (δ 0).val < 3 := (δ 0).isLt
      have htail := ih (fun j : Fin ℓ => δ j.succ)
      rw [pow_succ]
      omega

/-- Uniqueness of fixed-length base-three expansion with digits `0,1,2`. -/
theorem base3Value_injective :
    ∀ ℓ : ℕ, Function.Injective (@base3Value ℓ) := by
  intro ℓ
  induction ℓ with
  | zero =>
      intro a b h
      funext i
      exact Fin.elim0 i
  | succ ℓ ih =>
      intro a b h
      rw [base3Value_succ, base3Value_succ] at h
      have ha : (a 0).val < 3 := (a 0).isLt
      have hb : (b 0).val < 3 := (b 0).isLt
      have hmod := congrArg (fun z : ℕ => z % 3) h
      have h0val : (a 0).val = (b 0).val := by
        simpa [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_of_lt ha,
          Nat.mod_eq_of_lt hb] using hmod
      have h0 : a 0 = b 0 := by
        apply Fin.ext
        exact h0val
      have htailVal :
          base3Value (fun j : Fin ℓ => a j.succ) =
            base3Value (fun j : Fin ℓ => b j.succ) := by
        omega
      have htail :
          (fun j : Fin ℓ => a j.succ) =
            (fun j : Fin ℓ => b j.succ) := ih htailVal
      funext i
      refine Fin.cases h0 ?_ i
      intro j
      exact congrFun htail j

/-- Linear form with natural coefficients. -/
def linValue {d : ℕ} (a : Fin d → ℕ) (x : Fin d → ℕ) : ℕ :=
  ∑ i, a i * x i

/-- Injectivity of a linear form on the integer box `[0,Q-1]^d`. -/
def BoxInjective {d : ℕ} (a : Fin d → ℕ) (Q : ℕ) : Prop :=
  ∀ x y : Fin d → ℕ,
    (∀ i, x i < Q) →
    (∀ i, y i < Q) →
    linValue a x = linValue a y →
    x = y

/-- Ordinary ternary coefficient sum for a finite indexed family. -/
def ternaryValue {α : Type} [Fintype α]
    (b : α → ℕ) (δ : α → Fin 3) : ℕ :=
  ∑ p, (δ p).val * b p

/-- Coefficients obtained from `a_i` by adjoining powers of three. -/
def liftedCoeff {d ℓ : ℕ} (a : Fin d → ℕ) (p : Fin d × Fin ℓ) : ℕ :=
  3 ^ p.2.val * a p.1

/-- Collapse each block of `ℓ` ternary digits to one box coordinate. -/
def collapse {d ℓ : ℕ} (δ : Fin d × Fin ℓ → Fin 3) : Fin d → ℕ :=
  fun i => base3Value (fun j => δ (i, j))

/-- The ternary sum of the lifted coefficients is the original linear form
applied to the collapsed base-three coordinates. -/
theorem ternaryValue_liftedCoeff {d ℓ : ℕ} (a : Fin d → ℕ)
    (δ : Fin d × Fin ℓ → Fin 3) :
    ternaryValue (liftedCoeff a) δ = linValue a (collapse δ) := by
  change
    (∑ p : Fin d × Fin ℓ,
        (δ p).val * (3 ^ p.2.val * a p.1)) =
      ∑ i : Fin d, a i * base3Value (fun j => δ (i, j))
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  rw [base3Value, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

/-- Base-three lift from box injectivity to ternary coefficient injectivity. -/
theorem baseThreeLift_injective {d ℓ : ℕ} (a : Fin d → ℕ)
    (hbox : BoxInjective a (3 ^ ℓ)) :
    Function.Injective (ternaryValue (liftedCoeff (ℓ := ℓ) a)) := by
  intro δ δ' hsum
  rw [ternaryValue_liftedCoeff a δ, ternaryValue_liftedCoeff a δ'] at hsum
  have hcollapse : collapse δ = collapse δ' := by
    apply hbox
    · intro i
      change base3Value (fun j : Fin ℓ => δ (i, j)) < 3 ^ ℓ
      exact base3Value_lt_pow ℓ (fun j => δ (i, j))
    · intro i
      change base3Value (fun j : Fin ℓ => δ' (i, j)) < 3 ^ ℓ
      exact base3Value_lt_pow ℓ (fun j => δ' (i, j))
    · exact hsum
  funext p
  rcases p with ⟨i, j⟩
  have hrow :
      (fun k : Fin ℓ => δ (i, k)) =
        (fun k : Fin ℓ => δ' (i, k)) := by
    apply base3Value_injective ℓ
    simpa [collapse] using congrFun hcollapse i
  exact congrFun hrow j

/-! ## The Erdős--Sárközy quantity and the Korsky implication -/

/-- The subset sums of `A` contain no nonconstant three-term arithmetic progression. -/
def SubsetSumsThreeAPFree (A : Finset ℕ) : Prop :=
  ∀ S T U : Finset ℕ,
    S ⊆ A → T ⊆ A → U ⊆ A →
    S.sum id + U.sum id = 2 * T.sum id →
    S.sum id = T.sum id ∧ T.sum id = U.sum id

/-- A witness for the inequality `g₃(n) ≤ N`. -/
def G3Witness (n N : ℕ) : Prop :=
  ∃ A : Finset ℕ,
    A.card = n ∧ A ⊆ Finset.Icc 1 N ∧ SubsetSumsThreeAPFree A

/-- A ternary-injective coefficient family is itself injectively indexed. -/
theorem coeff_injective_of_ternary_injective {α : Type} [Fintype α]
    (b : α → ℕ) (hinj : Function.Injective (ternaryValue b)) :
    Function.Injective b := by
  classical
  intro i j hij
  let e : α → α → Fin 3 := fun q p => if p = q then 1 else 0
  have heval (q : α) : ternaryValue b (e q) = b q := by
    unfold ternaryValue
    classical
    rw [Finset.sum_eq_single q]
    · simp [e]
    · intro x _ hx
      simp [e, hx]
    · simp
  have hv : ternaryValue b (e i) = ternaryValue b (e j) := by
    rw [heval i, heval j]
    exact hij
  have he := hinj hv
  by_contra hne
  have hi := congrFun he i
  simp [e, hne] at hi

/-- Digit vector representing the sum of two indicator vectors. -/
def pairDigit {α : Type} [DecidableEq α]
    (S U : Finset α) (i : α) : Fin 3 :=
  if i ∈ S then
    if i ∈ U then 2 else 1
  else
    if i ∈ U then 1 else 0

/-- Digit vector representing twice one indicator vector. -/
def doubleDigit {α : Type} [DecidableEq α]
    (T : Finset α) (i : α) : Fin 3 :=
  if i ∈ T then 2 else 0

/-- The digit vector `pairDigit S U` evaluates to the sum over `S` plus the sum over `U`. -/
theorem ternaryValue_pairDigit {α : Type} [Fintype α] [DecidableEq α]
    (b : α → ℕ) (S U : Finset α) :
    ternaryValue b (pairDigit S U) = S.sum b + U.sum b := by
  classical
  unfold ternaryValue
  calc
    (∑ i, (pairDigit S U i).val * b i) =
        ∑ i, ((if i ∈ S then 1 else 0) * b i +
          (if i ∈ U then 1 else 0) * b i) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hS : i ∈ S <;> by_cases hU : i ∈ U <;>
        simp [pairDigit, hS, hU, two_mul]
    _ = (∑ i, (if i ∈ S then 1 else 0) * b i) +
          ∑ i, (if i ∈ U then 1 else 0) * b i := by
      rw [Finset.sum_add_distrib]
    _ = S.sum b + U.sum b := by simp

/-- The digit vector `doubleDigit T` evaluates to twice the sum over `T`. -/
theorem ternaryValue_doubleDigit {α : Type} [Fintype α] [DecidableEq α]
    (b : α → ℕ) (T : Finset α) :
    ternaryValue b (doubleDigit T) = 2 * T.sum b := by
  classical
  unfold ternaryValue
  calc
    (∑ i, (doubleDigit T i).val * b i) =
        ∑ i, 2 * (if i ∈ T then b i else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases hT : i ∈ T <;> simp [doubleDigit, hT]
    _ = 2 * ∑ i, (if i ∈ T then b i else 0) := by
      rw [Finset.mul_sum]
    _ = 2 * T.sum b := by simp

/-- Ternary coefficient injectivity implies that the subset sums are 3-AP-free. -/
theorem subsetSumsThreeAPFree_image_of_ternary_injective
    {α : Type} [Fintype α] (b : α → ℕ)
    (hinj : Function.Injective (ternaryValue b)) :
    SubsetSumsThreeAPFree (Finset.univ.image b) := by
  classical
  have hb : Function.Injective b := coeff_injective_of_ternary_injective b hinj
  intro S T U hS hT hU hEq
  obtain ⟨IS, hIS⟩ := Finset.subset_univ_image_iff.mp hS
  obtain ⟨IT, hIT⟩ := Finset.subset_univ_image_iff.mp hT
  obtain ⟨IU, hIU⟩ := Finset.subset_univ_image_iff.mp hU
  have hsum_image (V : Finset α) : (V.image b).sum id = V.sum b := by
    exact Finset.sum_image (fun p hp q hq hpq => hb hpq)
  have hEqIdx : IS.sum b + IU.sum b = 2 * IT.sum b := by
    rw [← hsum_image IS, ← hsum_image IU, ← hsum_image IT, hIS, hIU, hIT]
    exact hEq
  have hdigit : pairDigit IS IU = doubleDigit IT := by
    apply hinj
    rw [ternaryValue_pairDigit, ternaryValue_doubleDigit]
    exact hEqIdx
  have hIST : IS = IT := by
    ext i
    have hi := congrFun hdigit i
    by_cases hS' : i ∈ IS <;> by_cases hT' : i ∈ IT <;> by_cases hU' : i ∈ IU <;>
      simp [pairDigit, doubleDigit, hS', hT', hU'] at hi ⊢
  have hITU : IT = IU := by
    ext i
    have hi := congrFun hdigit i
    by_cases hS' : i ∈ IS <;> by_cases hT' : i ∈ IT <;> by_cases hU' : i ∈ IU <;>
      simp [pairDigit, doubleDigit, hS', hT', hU'] at hi ⊢
  have hST : S = T := hIS.symm.trans ((congrArg (Finset.image b) hIST).trans hIT)
  have hTU : T = U := hIT.symm.trans ((congrArg (Finset.image b) hITU).trans hIU)
  constructor
  · rw [hST]
  · rw [hTU]

/-- A positive ternary-injective indexed family bounded by `N` gives a `g₃` witness. -/
theorem g3Witness_of_ternary_injective {α : Type} [Fintype α]
    (b : α → ℕ) (N : ℕ)
    (hpos : ∀ i, 0 < b i)
    (hinj : Function.Injective (ternaryValue b))
    (hbound : ∀ i, b i ≤ N) :
    G3Witness (Fintype.card α) N := by
  classical
  have hb : Function.Injective b := coeff_injective_of_ternary_injective b hinj
  let A : Finset ℕ := Finset.univ.image b
  refine ⟨A, ?_, ?_, ?_⟩
  · simp [A, Finset.card_image_of_injective _ hb]
  · intro x hx
    change x ∈ Finset.univ.image b at hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_Icc.mpr ⟨Nat.succ_le_of_lt (hpos i), hbound i⟩
  · simpa [A] using subsetSumsThreeAPFree_image_of_ternary_injective b hinj

/-- Powers of three supply a witness for every cardinality, so the minimum defining `g3` exists. -/
theorem exists_g3Witness (n : ℕ) : ∃ N : ℕ, G3Witness n N := by
  let b : Fin n → ℕ := fun i => 3 ^ i.val
  refine ⟨3 ^ n, ?_⟩
  have hinj : Function.Injective (ternaryValue b) := by
    intro δ δ' h
    apply base3Value_injective n
    simpa [ternaryValue, base3Value, b, Nat.mul_comm] using h
  have hpos : ∀ i : Fin n, 0 < b i := by
    intro i
    positivity
  have hbound : ∀ i : Fin n, b i ≤ 3 ^ n := by
    intro i
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_of_lt i.isLt)
  simpa only [Fintype.card_fin] using
    (g3Witness_of_ternary_injective b (3 ^ n) hpos hinj hbound)

/-- The Erdős--Sárközy function, defined as the least admissible upper endpoint. -/
noncomputable def g3 (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_g3Witness n)

/-- Any explicit witness bounds `g3`. -/
theorem g3_le_of_witness {n N : ℕ} (h : G3Witness n N) : g3 n ≤ N := by
  classical
  unfold g3
  exact Nat.find_min' (exists_g3Witness n) h

/-- Directly formalized upper-bound direction of Korsky's characterization. -/
theorem g3_le_of_ternary_injective {α : Type} [Fintype α]
    (b : α → ℕ) (N : ℕ)
    (hpos : ∀ i, 0 < b i)
    (hinj : Function.Injective (ternaryValue b))
    (hbound : ∀ i, b i ≤ N) :
    g3 (Fintype.card α) ≤ N :=
  g3_le_of_witness (g3Witness_of_ternary_injective b N hpos hinj hbound)

/-- Finite upper bound obtained from box injectivity, with no external Korsky hypothesis. -/
theorem g3_le_of_boxInjective
    {d ℓ N : ℕ} (a : Fin d → ℕ)
    (ha : ∀ i, 0 < a i)
    (hbox : BoxInjective a (3 ^ ℓ))
    (hbound : ∀ p : Fin d × Fin ℓ, liftedCoeff a p ≤ N) :
    g3 (d * ℓ) ≤ N := by
  have hinj : Function.Injective
      (ternaryValue (liftedCoeff (ℓ := ℓ) a)) :=
    baseThreeLift_injective a hbox
  have hpos : ∀ p : Fin d × Fin ℓ, 0 < liftedCoeff a p := by
    intro p
    unfold liftedCoeff
    exact Nat.mul_pos (pow_pos (by norm_num) _) (ha p.1)
  have hg : g3 (Fintype.card (Fin d × Fin ℓ)) ≤ N :=
    g3_le_of_ternary_injective (liftedCoeff (ℓ := ℓ) a) N hpos hinj hbound
  simpa using hg

/-- Real-valued form of the finite upper bound. -/
theorem g3_real_le_of_boxInjective
    {d ℓ : ℕ} (a : Fin d → ℕ)
    (ha : ∀ i, 0 < a i)
    (hbox : BoxInjective a (3 ^ ℓ))
    {X : ℝ} (hX : 0 ≤ X)
    (hbound : ∀ p : Fin d × Fin ℓ, (liftedCoeff a p : ℝ) ≤ X) :
    (g3 (d * ℓ) : ℝ) ≤ X := by
  have hnat : ∀ p : Fin d × Fin ℓ, liftedCoeff a p ≤ ⌊X⌋₊ := by
    intro p
    exact Nat.le_floor (hbound p)
  have hg : g3 (d * ℓ) ≤ ⌊X⌋₊ :=
    g3_le_of_boxInjective a ha hbox hnat
  have hgcast : (g3 (d * ℓ) : ℝ) ≤ (⌊X⌋₊ : ℝ) := by
    exact_mod_cast hg
  exact hgcast.trans (Nat.floor_le hX)

/-! ## Relation-free families and box injectivity -/

/-- A bounded-relation-free natural family is injective on the corresponding box. -/
theorem boxInjective_of_relationFree {d Q : ℕ} (a : Fin d → ℕ)
    (hf : ErdosCounter.RelationFree a Q) : BoxInjective a Q := by
  intro x y hx hy hsum
  let c : Fin d → ℤ := fun i => (x i : ℤ) - (y i : ℤ)
  have hcabs : ∀ i, |c i| < (Q : ℤ) := by
    intro i
    have hxi : (x i : ℤ) < (Q : ℤ) := by exact_mod_cast hx i
    have hyi : (y i : ℤ) < (Q : ℤ) := by exact_mod_cast hy i
    have hx0 : (0 : ℤ) ≤ x i := by positivity
    have hy0 : (0 : ℤ) ≤ y i := by positivity
    rw [abs_lt]
    constructor <;> dsimp [c] <;> omega
  have hsumNat : (∑ i, a i * x i) = ∑ i, a i * y i := by
    simpa [linValue] using hsum
  have hsumZ : (∑ i, (a i : ℤ) * (x i : ℤ)) =
      ∑ i, (a i : ℤ) * (y i : ℤ) := by
    exact_mod_cast hsumNat
  have hrel : (∑ i, (a i : ℤ) * c i) = 0 := by
    simp [c, mul_sub, Finset.sum_sub_distrib, hsumZ]
  have hc0 := hf c hcabs hrel
  funext i
  have hi := congrFun hc0 i
  dsimp [c] at hi
  have : (x i : ℤ) = (y i : ℤ) := sub_eq_zero.mp hi
  exact_mod_cast this

end

end ErdosSarkozy817
