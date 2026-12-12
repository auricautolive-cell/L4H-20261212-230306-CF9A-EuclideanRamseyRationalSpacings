import Mathlib

def ramseyCongruentToInterval (t v : ℝ) (bounds : Set ℝ) : Prop :=
  ∃ x ∈ bounds, ∃ z : ℤ, v = x + z*t

def ramseyRationalSpacings : Prop :=
  ∀ (T A B c d : ℝ) (a b : ℕ),
    0 < A → A ≤ B → B < T → c ≤ d → 0 < a → 0 < b → a.Coprime b →
    let possible := ∃ k : Fin b, ∃ r ∈ Set.Icc A B,
      ramseyCongruentToInterval T ((a : ℝ)/b * (T*k.val+r)) (Set.Icc c d)
    (possible ↔ ⌈((b : ℝ)*c-(a : ℝ)*B)/T⌉ ≤ ⌊((b : ℝ)*d-(a : ℝ)*A)/T⌋) ∧
    ((a : ℝ)*(B-A)+(b : ℝ)*(d-c) ≥ T → possible)

def wishpool_target_prop : Prop :=
  ramseyRationalSpacings
