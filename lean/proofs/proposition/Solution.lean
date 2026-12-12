import Target

private theorem ramseyIntegerRepresentative {a b : ℕ} (hb : 0 < b) (hab : a.Coprime b)
    (m : ℤ) : ∃ (k : Fin b) (z : ℤ), m = (a : ℤ)*k.val - (b : ℤ)*z := by
  have bezout := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one, Nat.cast_one] at bezout
  have hbz : 0 < (b : ℤ) := by exact_mod_cast hb
  let x := m * Nat.gcdA a b
  let y := m * Nat.gcdB a b
  let j := x % (b : ℤ)
  have hj0 : 0 ≤ j := Int.emod_nonneg _ hbz.ne'
  have hjb : j < (b : ℤ) := Int.emod_lt_of_pos _ hbz
  let k : Fin b := ⟨j.toNat, by
    exact_mod_cast (show (j.toNat : ℤ) < b by rwa [Int.toNat_of_nonneg hj0])⟩
  refine ⟨k, -y - (a : ℤ)*(x/(b : ℤ)), ?_⟩
  have hk : (k.val : ℤ) = j := Int.toNat_of_nonneg hj0
  have hmod : j + (b : ℤ)*(x/(b : ℤ)) = x := Int.emod_add_mul_ediv x b
  have hx : m = (a : ℤ)*x + (b : ℤ)*y := by
    dsimp [x, y]
    linear_combination m * bezout
  rw [hk]
  linear_combination hx - (a : ℤ)*hmod

theorem wishpool_solution : wishpool_target_prop := by
  intro T A B c d a b hA hAB hBT hcd ha hb hab
  have hT : 0 < T := by linarith
  have haR : 0 < (a : ℝ) := by exact_mod_cast ha
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hb
  dsimp only
  let L := ((b : ℝ)*c - (a : ℝ)*B)/T
  let H := ((b : ℝ)*d - (a : ℝ)*A)/T
  let P : Prop := ∃ k : Fin b, ∃ r ∈ Set.Icc A B,
    ramseyCongruentToInterval T ((a : ℝ)/b * (T*k.val+r)) (Set.Icc c d)
  change (P ↔ ⌈L⌉ ≤ ⌊H⌋) ∧ (_ → P)
  have main : P ↔ ⌈L⌉ ≤ ⌊H⌋ := by
    constructor
    · rintro ⟨k,r,hr,x,hx,z,eq⟩
      have lin : (b : ℝ)*x - (a : ℝ)*r = T*((a : ℝ)*k.val - (b : ℝ)*z) := by
        field_simp [ne_of_gt hbR] at eq
        linarith [eq]
      let m : ℤ := (a : ℤ)*k.val - (b : ℤ)*z
      have hm : (m : ℝ) = (a : ℝ)*k.val - (b : ℝ)*z := by dsimp [m]; push_cast; rfl
      have hlow : L ≤ (m : ℝ) := (div_le_iff₀ hT).mpr (by
        rw [hm]
        linarith [lin, mul_le_mul_of_nonneg_left hx.1 hbR.le,
          mul_le_mul_of_nonneg_left hr.2 haR.le])
      have hhigh : (m : ℝ) ≤ H := (le_div_iff₀ hT).mpr (by
        rw [hm]
        linarith [lin, mul_le_mul_of_nonneg_left hx.2 hbR.le,
          mul_le_mul_of_nonneg_left hr.1 haR.le])
      exact (Int.ceil_le.mpr hlow).trans (Int.le_floor.mpr hhigh)
    · intro h
      let m : ℤ := ⌈L⌉
      have hlo : (b : ℝ)*c - (a : ℝ)*B ≤ (m : ℝ)*T :=
        (div_le_iff₀ hT).mp (Int.le_ceil L)
      have hhi : (m : ℝ)*T ≤ (b : ℝ)*d - (a : ℝ)*A :=
        (le_div_iff₀ hT).mp (Int.le_floor.mp h)
      obtain ⟨k,z,hk⟩ := ramseyIntegerRepresentative hb hab m
      have hkr : (m : ℝ) = (a : ℝ)*k.val - (b : ℝ)*z := by exact_mod_cast hk
      let r := max A (((b : ℝ)*c - (m : ℝ)*T)/(a : ℝ))
      have hrA : A ≤ r := le_max_left _ _
      have hrB : r ≤ B := max_le hAB ((div_le_iff₀ haR).mpr (by linarith))
      have hrc : ((b : ℝ)*c - (m : ℝ)*T)/(a : ℝ) ≤ r := le_max_right _ _
      have hrd : r ≤ ((b : ℝ)*d - (m : ℝ)*T)/(a : ℝ) := by
        apply max_le
        · apply (le_div_iff₀ haR).mpr
          linarith
        · apply div_le_div_of_nonneg_right _ haR.le
          linarith [mul_le_mul_of_nonneg_left hcd hbR.le]
      let x := ((m : ℝ)*T + (a : ℝ)*r)/(b : ℝ)
      have hc : c ≤ x := (le_div_iff₀ hbR).mpr (by linarith [(div_le_iff₀ haR).mp hrc])
      have hd : x ≤ d := (div_le_iff₀ hbR).mpr (by linarith [(le_div_iff₀ haR).mp hrd])
      refine ⟨k,r,⟨hrA,hrB⟩,x,⟨hc,hd⟩,z,?_⟩
      dsimp [x]
      field_simp [ne_of_gt hbR]
      rw [hkr]
      ring
  refine ⟨main, fun hw => main.mpr ?_⟩
  apply Int.le_floor.mpr
  refine (Int.ceil_lt_add_one L).le.trans ?_
  dsimp [L,H]
  rw [← (div_self (ne_of_gt hT) : T/T = 1), ← add_div]
  exact div_le_div_of_nonneg_right (by linarith [hw]) hT.le
