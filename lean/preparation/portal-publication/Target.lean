import Mathlib

/-- Three subset sums in arithmetic progression must have the same value.
The subsets may be empty. -/
def erdosSarkozySubsetSumsThreeAPFree (A : Finset ℕ) : Prop :=
  ∀ S T U : Finset ℕ,
    S ⊆ A → T ⊆ A → U ⊆ A →
    S.sum id + U.sum id = 2 * T.sum id →
    S.sum id = T.sum id ∧ T.sum id = U.sum id

/-- The least upper endpoint allowing an admissible set of size `n`. -/
noncomputable def erdosSarkozyThreeAPThreshold (n : ℕ) : ℕ :=
  sInf {N : ℕ | ∃ A : Finset ℕ,
    A.card = n ∧ A ⊆ Finset.Icc 1 N ∧ erdosSarkozySubsetSumsThreeAPFree A}

/-- The positive assertion in the three-term subquestion of Erdős Problem 817. -/
def wishpool_target_prop : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ, 0 < n₀ ∧
    ∀ n : ℕ, n₀ ≤ n → c * (3 : ℝ) ^ n ≤ (erdosSarkozyThreeAPThreshold n : ℝ)
