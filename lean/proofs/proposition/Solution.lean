import Target
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

private theorem stirling_pos {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    0 < Nat.stirlingFirst n k := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    by_cases h : k = n + 1
    · subst k
      rw [Nat.stirlingFirst_self]
      decide
    · have hn : 0 < n := by omega
      rw [Nat.stirlingFirst_succ_left n k (by omega)]
      exact Nat.add_pos_left (Nat.mul_pos hn (ih hk (by omega))) _

/-- The adjacent-column ratio, taken in the positive part of each row. -/
private def cycleRatio (n k : ℕ) : ℚ :=
  (Nat.stirlingFirst n (k - 1) : ℚ) / Nat.stirlingFirst n k

private theorem ratio_nonneg (n k : ℕ) : 0 ≤ cycleRatio n k := by
  unfold cycleRatio
  positivity

private theorem ratio_zero (n : ℕ) (hn : 0 < n) : cycleRatio n 0 = 0 := by
  cases n with
  | zero => omega
  | succ n => simp [cycleRatio]

private theorem ratio_one (n : ℕ) (hn : 0 < n) : cycleRatio n 1 = 0 := by
  cases n with
  | zero => omega
  | succ n => simp [cycleRatio]

private def updateRatio (s a b : ℚ) : ℚ := a * (s + b) / (s + a)

private theorem ratio_update {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) :
    cycleRatio (n + 1) k = updateRatio n (cycleRatio n k) (cycleRatio n (k - 1)) := by
  obtain _ | _ | k := k
  · simp [ratio_zero n hn, ratio_zero (n + 1) (by omega), updateRatio]
  · simp [ratio_one n hn, ratio_one (n + 1) (by omega), updateRatio]
  have ha : (0 : ℚ) < Nat.stirlingFirst n (k + 2) := by
    exact_mod_cast stirling_pos (k := k + 2) (by omega) hk
  have hb : (0 : ℚ) < Nat.stirlingFirst n (k + 1) := by
    exact_mod_cast stirling_pos (k := k + 1) (by omega) (by omega : k + 1 ≤ n)
  have hc : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  simp only [cycleRatio, updateRatio, show k + 2 - 1 = k + 1 by omega,
    show k + 1 - 1 = k by omega, Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul]
  field_simp

private theorem ratio_diagonal_update (n : ℕ) (hn : 0 < n) :
    cycleRatio (n + 1) (n + 1) = (n : ℚ) + cycleRatio n n := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [cycleRatio, Nat.add_sub_cancel, Nat.stirlingFirst_self, Nat.cast_one, div_one]
    rw [Nat.stirlingFirst_succ_left (n + 1) (n + 1) (by omega)]
    simp [Nat.stirlingFirst_self]

private theorem update_mono_left {s a A b : ℚ}
    (hs : 0 < s) (ha : 0 ≤ a) (hA : a ≤ A) (hb : 0 ≤ s + b) :
    updateRatio s a b ≤ updateRatio s A b := by
  have h₁ : 0 < s + a := by linarith
  have h₂ : 0 < s + A := by linarith
  unfold updateRatio
  apply (div_le_div_iff₀ h₁ h₂).2
  nlinarith [mul_nonneg (mul_nonneg hs.le hb) (sub_nonneg.mpr hA)]

private theorem update_mono_right {s a b B : ℚ}
    (hs : 0 < s) (ha : 0 ≤ a) (hb : b ≤ B) :
    updateRatio s a b ≤ updateRatio s a B := by
  unfold updateRatio
  apply div_le_div_of_nonneg_right _ (by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith) ha

private theorem update_diagonal_bound {s a b : ℚ}
    (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ s + b) :
    updateRatio s a b ≤ s + b := by
  unfold updateRatio
  apply (div_le_iff₀ (by linarith : 0 < s + a)).2
  nlinarith [mul_nonneg hs.le hb]

/-- Along a line of fixed nonnegative gap, the ratio update is convex. -/
private theorem update_on_line {s a g : ℚ}
    (hs : 0 < s) (hg : 0 ≤ g) (ha : 0 ≤ a - g) :
    2 * updateRatio s a (a - g) ≤
      updateRatio s (a + g) a + updateRatio s (a - g) (a - 2 * g) := by
  have h₁ : 0 < s + a := by linarith
  have h₂ : 0 < s + (a + g) := by linarith
  have h₃ : 0 < s + (a - g) := by linarith
  have hidentity :
      updateRatio s (a + g) a + updateRatio s (a - g) (a - 2 * g) -
          2 * updateRatio s a (a - g) =
        2 * s * g ^ 3 / ((s + a) * (s + (a + g)) * (s + (a - g))) := by
    unfold updateRatio
    field_simp
    ring
  have hquotient : 0 ≤ 2 * s * g ^ 3 / ((s + a) * (s + (a + g)) * (s + (a - g))) := by
    positivity
  linarith

private theorem step_of_convex_row {n : ℕ} (hn : 0 < n)
    (convex : ∀ j : ℕ, j + 2 ≤ n →
      cycleRatio n (j + 1) - cycleRatio n j ≤
        cycleRatio n (j + 2) - cycleRatio n (j + 1))
    (j : ℕ) (hj : j + 1 ≤ n) : cycleRatio n j ≤ cycleRatio n (j + 1) := by
  induction j with
  | zero => rw [ratio_zero n hn, ratio_one n hn]
  | succ j ih => linarith [convex j hj, ih (by omega)]

/-- The successive gaps between adjacent-column ratios increase across each row. -/
private theorem convex_row (n j : ℕ) (hj : j + 2 ≤ n) :
    cycleRatio n (j + 1) - cycleRatio n j ≤
      cycleRatio n (j + 2) - cycleRatio n (j + 1) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      rw [ratio_zero (n + 1) (by omega), ratio_one (n + 1) (by omega)]
      simpa using ratio_nonneg (n + 1) 2
    | succ j =>
      have hn : 0 < n := by omega
      have hs : (0 : ℚ) < n := by exact_mod_cast hn
      let a := cycleRatio n (j + 2)
      let b := cycleRatio n (j + 1)
      let g := a - b
      have hg : 0 ≤ g := sub_nonneg.mpr (step_of_convex_row hn ih (j + 1) (by omega))
      have hgap : a - g = b := by dsimp [g]; ring
      have hb : 0 ≤ a - g := hgap ▸ ratio_nonneg n (j + 1)
      have hc : a - 2 * g ≤ cycleRatio n j := by
        dsimp [g, a, b]
        linarith [ih j (by omega)]
      have hlo : updateRatio n (a - g) (a - 2 * g) ≤ cycleRatio (n + 1) (j + 1) := by
        rw [ratio_update hn (by omega), Nat.add_sub_cancel, hgap]
        exact update_mono_right hs (ratio_nonneg n (j + 1)) hc
      have hmid : cycleRatio (n + 1) (j + 2) = updateRatio n a (a - g) := by
        rw [ratio_update hn (by omega), show j + 2 - 1 = j + 1 by omega, hgap]
      have hhi : updateRatio n (a + g) a ≤ cycleRatio (n + 1) (j + 3) := by
        have ha : 0 ≤ a := ratio_nonneg n (j + 2)
        have hsum : 0 ≤ (n : ℚ) + a := by linarith
        have hag : 0 ≤ a + g := add_nonneg ha hg
        by_cases hj' : j + 3 ≤ n
        · rw [ratio_update hn hj', show j + 3 - 1 = j + 2 by omega]
          apply update_mono_left hs hag _ hsum
          dsimp [g, a, b]
          linarith [ih (j + 1) hj']
        · have he : j + 3 = n + 1 := by omega
          have he' : j + 2 = n := by omega
          have haeq : a = cycleRatio n n := congrArg (cycleRatio n) he'
          rw [he, ratio_diagonal_update n hn]
          simpa only [haeq] using update_diagonal_bound hs hag hsum
      change cycleRatio (n + 1) (j + 2) - cycleRatio (n + 1) (j + 1) ≤
        cycleRatio (n + 1) (j + 3) - cycleRatio (n + 1) (j + 2)
      rw [hmid]
      linarith [update_on_line hs hg hb]

private theorem ratio_step {n : ℕ} (hn : 0 < n) (j : ℕ) (hj : j + 1 ≤ n) :
    cycleRatio n j ≤ cycleRatio n (j + 1) :=
  step_of_convex_row hn (convex_row n) j hj

private def ratioLoss (n k : ℕ) : ℚ := cycleRatio n k - cycleRatio (n + 1) k

private theorem ratio_loss_formula {n j : ℕ} (hn : 0 < n) (hj : j + 1 ≤ n) :
    ratioLoss n (j + 1) =
      (cycleRatio n (j + 1) / ((n : ℚ) + cycleRatio n (j + 1))) *
        (cycleRatio n (j + 1) - cycleRatio n j) := by
  have hs : (0 : ℚ) < n := by exact_mod_cast hn
  have hden : 0 < (n : ℚ) + cycleRatio n (j + 1) :=
    add_pos_of_pos_of_nonneg hs (ratio_nonneg n (j + 1))
  rw [ratioLoss, ratio_update hn hj, Nat.add_sub_cancel]
  unfold updateRatio
  field_simp
  ring

private theorem ratio_loss_nonneg {n j : ℕ} (hn : 0 < n) (hj : j + 1 ≤ n) :
    0 ≤ ratioLoss n (j + 1) := by
  have hs : (0 : ℚ) < n := by exact_mod_cast hn
  rw [ratio_loss_formula hn hj]
  exact mul_nonneg
    (div_nonneg (ratio_nonneg n (j + 1)) (add_nonneg hs.le (ratio_nonneg n (j + 1))))
    (sub_nonneg.mpr (ratio_step hn j hj))

private theorem ratio_weight_le {s t a b : ℚ}
    (hs : 0 < s) (hst : s ≤ t) (hb : 0 ≤ b) (hba : b ≤ a) :
    b / (t + b) ≤ a / (s + a) := by
  have ha : 0 ≤ a := hb.trans hba
  have h₁ : 0 < t + b := add_pos_of_pos_of_nonneg (hs.trans_le hst) hb
  have h₂ : 0 < s + a := add_pos_of_pos_of_nonneg hs ha
  apply (div_le_div_iff₀ h₁ h₂).2
  nlinarith [mul_le_mul_of_nonneg_right hba hs.le, mul_le_mul_of_nonneg_left hst ha]

private theorem ratio_loss_step {n j : ℕ} (hn : 0 < n) (hj : j + 1 ≤ n) :
    ratioLoss n j ≤ ratioLoss n (j + 1) := by
  cases j with
  | zero =>
    unfold ratioLoss at *
    rw [ratio_zero n hn, ratio_zero (n + 1) (by omega), sub_self]
    exact ratio_loss_nonneg hn hj
  | succ j =>
    have hs : (0 : ℚ) < n := by exact_mod_cast hn
    have hweight := ratio_weight_le hs (le_refl (n : ℚ))
      (ratio_nonneg n (j + 1)) (ratio_step hn (j + 1) hj)
    rw [ratio_loss_formula hn (by omega : j + 1 ≤ n), ratio_loss_formula hn hj]
    exact mul_le_mul hweight (convex_row n j hj)
      (sub_nonneg.mpr (ratio_step hn j (by omega)))
      (div_nonneg (ratio_nonneg n (j + 2)) (add_nonneg hs.le (ratio_nonneg n (j + 2))))

/-- For a fixed column, the one-step decrease of the ratio shrinks as the size grows. -/
private theorem ratio_loss_decreases {n j : ℕ} (hn : 0 < n) (hj : j + 1 ≤ n) :
    ratioLoss (n + 1) (j + 1) ≤ ratioLoss n (j + 1) := by
  have hs : (0 : ℚ) < n := by exact_mod_cast hn
  have ht : (n : ℚ) ≤ ((n + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.le_succ n
  have hq : cycleRatio (n + 1) (j + 1) ≤ cycleRatio n (j + 1) :=
    sub_nonneg.mp (ratio_loss_nonneg hn hj)
  have hweight := ratio_weight_le hs ht (ratio_nonneg (n + 1) (j + 1)) hq
  have hstep := ratio_loss_step hn hj
  unfold ratioLoss at hstep
  rw [ratio_loss_formula (by omega : 0 < n + 1) (by omega : j + 1 ≤ n + 1),
    ratio_loss_formula hn hj]
  exact mul_le_mul hweight (by linarith)
    (sub_nonneg.mpr (ratio_step (by omega) j (by omega)))
    (div_nonneg (ratio_nonneg n (j + 1)) (add_nonneg hs.le (ratio_nonneg n (j + 1))))

private theorem ratio_of_sizes {m j : ℕ} (hm : j + 1 ≤ m) :
    (Nat.stirlingFirst (m + 1) (j + 1) : ℚ) / Nat.stirlingFirst m (j + 1) =
      (m : ℚ) + cycleRatio m (j + 1) := by
  have h : (Nat.stirlingFirst m (j + 1) : ℚ) ≠ 0 := by
    exact_mod_cast (stirling_pos (by omega) hm).ne'
  simp [Nat.stirlingFirst_succ_succ, add_div, mul_div_cancel_right₀ _ h, cycleRatio]

private theorem center_comparison {m j : ℕ} (hm : j + 1 ≤ m) :
    (Nat.stirlingFirst (m + 1) (j + 1) ^ 2 ≤
        Nat.stirlingFirst m (j + 1) * Nat.stirlingFirst (m + 2) (j + 1) ↔
      ratioLoss m (j + 1) ≤ 1) ∧
    (Nat.stirlingFirst m (j + 1) * Nat.stirlingFirst (m + 2) (j + 1) ≤
        Nat.stirlingFirst (m + 1) (j + 1) ^ 2 ↔
      1 ≤ ratioLoss m (j + 1)) := by
  let A : ℚ := Nat.stirlingFirst m (j + 1)
  let B : ℚ := Nat.stirlingFirst (m + 1) (j + 1)
  let C : ℚ := Nat.stirlingFirst (m + 2) (j + 1)
  have hA : 0 < A := by
    dsimp [A]
    exact_mod_cast stirling_pos (by omega : 0 < j + 1) hm
  have hB : 0 < B := by
    dsimp [B]
    exact_mod_cast stirling_pos (by omega : 0 < j + 1) (by omega : j + 1 ≤ m + 1)
  have hab : B / A = (m : ℚ) + cycleRatio m (j + 1) := ratio_of_sizes hm
  have hbc : C / B = (m : ℚ) + 1 + cycleRatio (m + 1) (j + 1) := by
    simpa using ratio_of_sizes (by omega : j + 1 ≤ m + 1)
  have hv : (B ^ 2 ≤ A * C) ↔ ratioLoss m (j + 1) ≤ 1 := by
    rw [sq, mul_comm A C, ← div_le_div_iff₀ hA hB, hab, hbc, ratioLoss]
    constructor <;> intro h <;> linarith
  have hc : (A * C ≤ B ^ 2) ↔ 1 ≤ ratioLoss m (j + 1) := by
    rw [sq, mul_comm A C, ← div_le_div_iff₀ hB hA, hab, hbc, ratioLoss]
    constructor <;> intro h <;> linarith
  constructor
  · convert hv using 1
    dsimp [A, B, C]
    norm_cast
  · convert hc using 1
    dsimp [A, B, C]
    norm_cast

private theorem exists_small_loss (j : ℕ) :
    ∃ m : ℕ, j + 1 ≤ m ∧ ratioLoss m (j + 1) ≤ 1 := by
  by_contra! h
  have bound (t : ℕ) :
      cycleRatio (j + 1 + t) (j + 1) + (t : ℚ) ≤ cycleRatio (j + 1) (j + 1) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have hstep := h (j + 1 + t) (by omega)
      unfold ratioLoss at hstep
      change cycleRatio (j + 1 + t + 1) (j + 1) + ((t + 1 : ℕ) : ℚ) ≤ _
      rw [Nat.cast_add, Nat.cast_one]
      linarith
  let t := Nat.stirlingFirst (j + 1) j + 1
  have ht : (t : ℚ) = cycleRatio (j + 1) (j + 1) + 1 := by
    simp [t, cycleRatio, Nat.stirlingFirst_self]
  linarith [bound t, ratio_nonneg (j + 1 + t) (j + 1)]

private theorem ratio_loss_antitone {j m M : ℕ} (hm : j + 1 ≤ m) (hmM : m ≤ M) :
    ratioLoss M (j + 1) ≤ ratioLoss m (j + 1) := by
  induction M, hmM using Nat.le_induction with
  | base => rfl
  | succ M hM ih =>
    exact (ratio_loss_decreases (by omega) (hm.trans hM)).trans ih

/-- The first-kind columns have one transition from log-concavity to log-convexity. -/
theorem liang_sagan_conjecture_8_8 : wishpool_target_prop := by
  intro k
  cases k with
  | zero =>
    refine ⟨1, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp
  | succ j =>
    let h := exists_small_loss j
    let M := Nat.find h
    have hM : j + 1 ≤ M ∧ ratioLoss M (j + 1) ≤ 1 := Nat.find_spec h
    refine ⟨(M : Int) + 1, ?_⟩
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    constructor
    · intro hbefore
      by_cases hm : j + 1 ≤ m
      · have hloss : 1 < ratioLoss m (j + 1) := by
          apply lt_of_not_ge
          intro hsmall
          have hmin : M ≤ m := Nat.find_min' h ⟨hm, hsmall⟩
          omega
        exact (center_comparison hm).2.mpr hloss.le
      · simp [Nat.stirlingFirst_eq_zero_of_lt (by omega : m < j + 1)]
    · intro hafter
      have hmM : M ≤ m := by omega
      exact (center_comparison (hM.1.trans hmM)).1.mpr
        ((ratio_loss_antitone hM.1 hmM).trans hM.2)

theorem wishpool_solution : wishpool_target_prop :=
  liang_sagan_conjecture_8_8
