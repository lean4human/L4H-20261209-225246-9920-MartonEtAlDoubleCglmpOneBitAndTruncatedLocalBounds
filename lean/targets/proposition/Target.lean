import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

open MeasureTheory

/-- Inputs of the double game: the input bits `(x, x')` of the two copies. -/
abbrev MartonDoubleCglmp.Inp := Fin 2 × Fin 2

/-- One copy of `CGLMP_d` is won on inputs `(x, y)` and outputs `(a, b)` when
`(0,0): a ≥ b`, `(0,1): a ≤ b`, `(1,0): a < b`, `(1,1): a ≥ b`. -/
abbrev MartonDoubleCglmp.copyWins {d : ℕ} (x y : Fin 2) (a b : Fin d) : Prop :=
  (x = 0 ∧ y = 0 ∧ b ≤ a) ∨ (x = 0 ∧ y = 1 ∧ a ≤ b) ∨ (x = 1 ∧ y = 0 ∧ a < b) ∨
    (x = 1 ∧ y = 1 ∧ b ≤ a)

/-- The double game is won when both copies are won. -/
abbrev MartonDoubleCglmp.wins {d : ℕ} (X Y : MartonDoubleCglmp.Inp) (A B : Fin d × Fin d) : Prop :=
  MartonDoubleCglmp.copyWins X.1 Y.1 A.1 B.1 ∧ MartonDoubleCglmp.copyWins X.2 Y.2 A.2 B.2

/-- The Bell expression `CGLMP_d^{⊗2}` restricted to the inputs `XS × YS`, on a behaviour `P`:
the total probability of winning. -/
def MartonDoubleCglmp.bell {d : ℕ} (XS YS : Finset MartonDoubleCglmp.Inp) (P : MartonDoubleCglmp.Inp → MartonDoubleCglmp.Inp → Fin d × Fin d → Fin d × Fin d → ℝ) : ℝ :=
  ∑ X ∈ XS, ∑ Y ∈ YS, ∑ A, ∑ B, if MartonDoubleCglmp.wins X Y A B then P X Y A B else 0

/-- A conditional distribution of an output given the hidden variable, measurable in it. -/
def MartonDoubleCglmp.IsResponse {d : ℕ} (r : ℝ → Fin d × Fin d → ℝ) : Prop :=
  (∀ A, Measurable fun t => r t A) ∧ (∀ t A, 0 ≤ r t A) ∧ ∀ t, ∑ A, r t A = 1

/-- Eq. (P_LHV): a local hidden-variable behaviour. -/
def MartonDoubleCglmp.IsLocal (d : ℕ) (P : MartonDoubleCglmp.Inp → MartonDoubleCglmp.Inp → Fin d × Fin d → Fin d × Fin d → ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∃ pA pB : MartonDoubleCglmp.Inp → ℝ → Fin d × Fin d → ℝ,
    (∀ X, MartonDoubleCglmp.IsResponse (pA X)) ∧ (∀ Y, MartonDoubleCglmp.IsResponse (pB Y)) ∧
      ∀ X Y A B, P X Y A B = ∫ t, pA X t A * pB Y t B ∂μ

/-- Eq. (P_LHV1bit): local hidden variables with one bit `l(X, λ)` sent from Alice to Bob. -/
def MartonDoubleCglmp.IsOneBitAB (d : ℕ) (P : MartonDoubleCglmp.Inp → MartonDoubleCglmp.Inp → Fin d × Fin d → Fin d × Fin d → ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∃ (pA : MartonDoubleCglmp.Inp → ℝ → Fin d × Fin d → ℝ)
    (l : MartonDoubleCglmp.Inp → ℝ → Bool) (pB : MartonDoubleCglmp.Inp → Bool → ℝ → Fin d × Fin d → ℝ),
    (∀ X, MartonDoubleCglmp.IsResponse (pA X)) ∧ (∀ X, Measurable (l X)) ∧ (∀ Y m, MartonDoubleCglmp.IsResponse (pB Y m)) ∧
      ∀ X Y A B, P X Y A B = ∫ t, pA X t A * pB Y (l X t) t B ∂μ

/-- The same with one bit `l(Y, λ)` sent from Bob to Alice. -/
def MartonDoubleCglmp.IsOneBitBA (d : ℕ) (P : MartonDoubleCglmp.Inp → MartonDoubleCglmp.Inp → Fin d × Fin d → Fin d × Fin d → ℝ) : Prop :=
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ ∃ (pA : MartonDoubleCglmp.Inp → Bool → ℝ → Fin d × Fin d → ℝ)
    (l : MartonDoubleCglmp.Inp → ℝ → Bool) (pB : MartonDoubleCglmp.Inp → ℝ → Fin d × Fin d → ℝ),
    (∀ X m, MartonDoubleCglmp.IsResponse (pA X m)) ∧ (∀ Y, Measurable (l Y)) ∧ (∀ Y, MartonDoubleCglmp.IsResponse (pB Y)) ∧
      ∀ X Y A B, P X Y A B = ∫ t, pA X (l Y t) t A * pB Y t B ∂μ

/-- The inputs `{00, 01, 11}` of the truncated games. -/
def MartonDoubleCglmp.symInputs : Finset MartonDoubleCglmp.Inp := {(0, 0), (0, 1), (1, 1)}

/-- Bob's inputs `{00, 11}` of the asymmetric truncated game. -/
def MartonDoubleCglmp.asymInputs : Finset MartonDoubleCglmp.Inp := {(0, 0), (1, 1)}

/-- The conjecture `L1bit(CGLMP_d^{⊗2}) = 12` (both directions) and the conjectured local bounds
`L([CGLMP_d^{⊗2}]_s) = 7` and `L([CGLMP_d^{⊗2}]_a) = 4`, for every `d ≥ 2`. -/
def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    IsGreatest {v | ∃ P, MartonDoubleCglmp.IsOneBitAB d P ∧ MartonDoubleCglmp.bell Finset.univ Finset.univ P = v} 12 ∧
    IsGreatest {v | ∃ P, MartonDoubleCglmp.IsOneBitBA d P ∧ MartonDoubleCglmp.bell Finset.univ Finset.univ P = v} 12 ∧
    IsGreatest {v | ∃ P, MartonDoubleCglmp.IsLocal d P ∧ MartonDoubleCglmp.bell MartonDoubleCglmp.symInputs MartonDoubleCglmp.symInputs P = v} 7 ∧
    IsGreatest {v | ∃ P, MartonDoubleCglmp.IsLocal d P ∧ MartonDoubleCglmp.bell MartonDoubleCglmp.symInputs MartonDoubleCglmp.asymInputs P = v} 4
