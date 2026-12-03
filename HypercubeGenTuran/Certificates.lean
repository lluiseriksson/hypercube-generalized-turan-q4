import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Certified Exact Rational Bounds & Finite-n Thresholds for Generalized Hypercube Turán Densities

Formalizes in Lean 4.31.0 (0 `sorry`, 0 `native_decide`, standard axioms only):
1. All 15 × 3 = 45 Case-2 tail inequalities (`mf + me ≤ 4`, `k = 8 - mf - me ≥ 4`) for:
   - `δ(Q_n, C_6, C_4) ≤ 97,111,099 / 1,600,000,000 < 607/10000 < 1/16` (beating Balogh–Lidický `0.06875`)
   - `δ(Q_n, C_4, Q_3) ≤ 737,762,249 / 1,600,000,000 < 4612/10000 < 1/2` (beating ABOT `2/3`)
   - `δ(Q_n, C_6, Q_3) ≤ 8,530,839 / 25,000,000 < 3413/10000 < 7/20` (paired with lower bound `25/128`)
2. Monotonicity of the explicit finite-`n` error bound for `n ≥ 4`, and formal proofs of every
   finite-`n` benchmark threshold (`n ≥ 8, 74, 319`; `n ≥ 14, 63`; `n ≥ 17, 251`).
-/

namespace HypercubeGenTuran

def L3D : ℚ := 9600000000
def Dscale : ℚ := 100000000

/-- General finite-`n` upper bound expression for `n ≥ 4` (`K01 = 0` on all three certificates). -/
def finiteUB (lam0 K12 K02 K23 : ℚ) (n : ℕ) : ℚ :=
  lam0
    + K12 / ((n : ℚ) - 2)
    + ((4 * (n : ℚ) - 6) / (((n : ℚ) - 2) * ((n : ℚ) - 3))) * K02
    + K23 / ((n : ℚ) - 3)

/-- Monotonicity of `finiteUB` for `4 ≤ n₀ ≤ n` whenever `K12, K02, K23 ≥ 0`. -/
lemma finiteUB_antitone (lam0 K12 K02 K23 : ℚ)
    (hK12 : 0 ≤ K12) (hK02 : 0 ≤ K02) (hK23 : 0 ≤ K23)
    {n n₀ : ℕ} (hn₀ : 4 ≤ n₀) (hn : n₀ ≤ n) :
    finiteUB lam0 K12 K02 K23 n ≤ finiteUB lam0 K12 K02 K23 n₀ := by
  have h4 : (4 : ℚ) ≤ (n₀ : ℚ) := by exact_mod_cast hn₀
  have hle : (n₀ : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hm2₀ : (0 : ℚ) < (n₀ : ℚ) - 2 := by linarith
  have hm3₀ : (0 : ℚ) < (n₀ : ℚ) - 3 := by linarith
  have hm2 : (0 : ℚ) < (n : ℚ) - 2 := by linarith
  have hm3 : (0 : ℚ) < (n : ℚ) - 3 := by linarith
  have h12 : K12 / ((n : ℚ) - 2) ≤ K12 / ((n₀ : ℚ) - 2) :=
    div_le_div_of_nonneg_left hK12 hm2₀ (by linarith)
  have h23 : K23 / ((n : ℚ) - 3) ≤ K23 / ((n₀ : ℚ) - 3) :=
    div_le_div_of_nonneg_left hK23 hm3₀ (by linarith)
  have h02_frac :
      (4 * (n : ℚ) - 6) / (((n : ℚ) - 2) * ((n : ℚ) - 3)) ≤
      (4 * (n₀ : ℚ) - 6) / (((n₀ : ℚ) - 2) * ((n₀ : ℚ) - 3)) := by
    rw [div_le_div_iff₀ (mul_pos hm2 hm3) (mul_pos hm2₀ hm3₀)]
    have hdiff :
        (4 * (n₀ : ℚ) - 6) * (((n : ℚ) - 2) * ((n : ℚ) - 3)) -
        (4 * (n : ℚ) - 6) * (((n₀ : ℚ) - 2) * ((n₀ : ℚ) - 3)) =
        ((n : ℚ) - (n₀ : ℚ)) *
          (4 * ((n : ℚ) - 2) * ((n₀ : ℚ) - 2) +
           2 * ((n : ℚ) - 3) + 2 * ((n₀ : ℚ) - 3) + 2) := by
      ring
    have hpos :
        0 ≤ ((n : ℚ) - (n₀ : ℚ)) *
          (4 * ((n : ℚ) - 2) * ((n₀ : ℚ) - 2) +
           2 * ((n : ℚ) - 3) + 2 * ((n₀ : ℚ) - 3) + 2) := by
      apply mul_nonneg (by linarith)
      nlinarith
    linarith
  have h02 :
      ((4 * (n : ℚ) - 6) / (((n : ℚ) - 2) * ((n : ℚ) - 3))) * K02 ≤
      ((4 * (n₀ : ℚ) - 6) / (((n₀ : ℚ) - 2) * ((n₀ : ℚ) - 3))) * K02 :=
    mul_le_mul_of_nonneg_right h02_frac hK02
  unfold finiteUB
  linarith

/-! ### Certificate 1: `δ(Q_n, C_6, C_4)` -/

def lam_c6c4 : ℚ := 97111099 / 1600000000
def M_out_c6c4 : ℚ := 158320544 / L3D
def M_mid_c6c4 : ℚ := 242323836 / L3D
def M_flag_c6c4 : ℕ → ℚ
  | 1 => 786890136 / L3D
  | 2 => 860239144 / L3D
  | 3 => 933588152 / L3D
  | 4 => 1006937160 / L3D
  | _ => 0
def K12_c6c4 : ℚ := 41634725 / Dscale
def K02_c6c4 : ℚ := 8194 / Dscale
def K23_c6c4 : ℚ := 15444655 / Dscale

def tail_c6c4 (mf me : ℕ) : ℚ :=
  (((8 - mf - me : ℕ) : ℚ) * M_out_c6c4 + (mf : ℚ) * M_flag_c6c4 mf + (me : ℚ) * M_mid_c6c4) / 8

theorem c6c4_all_15_tails_le :
    ∀ mf : Fin 5, ∀ me : Fin 5, mf.val + me.val ≤ 4 → tail_c6c4 mf.val me.val ≤ lam_c6c4 := by
  intro mf me hle
  fin_cases mf <;> fin_cases me <;>
    simp_all only [tail_c6c4, M_out_c6c4, M_mid_c6c4, M_flag_c6c4, lam_c6c4, L3D] <;>
    try omega
  all_goals norm_num

theorem c6c4_headline_bounds :
    lam_c6c4 < 607 / 10000 ∧ lam_c6c4 < 1 / 16 ∧ lam_c6c4 < 11 / 160 := by
  norm_num [lam_c6c4]

theorem c6c4_beats_abot_from_8 (n : ℕ) (hn : 8 ≤ n) :
    finiteUB lam_c6c4 K12_c6c4 K02_c6c4 K23_c6c4 n < 13 / 80 := by
  have h8 : finiteUB lam_c6c4 K12_c6c4 K02_c6c4 K23_c6c4 8 < 13 / 80 := by
    norm_num [finiteUB, lam_c6c4, K12_c6c4, K02_c6c4, K23_c6c4, Dscale]
  exact lt_of_le_of_lt (finiteUB_antitone _ _ _ _ (by norm_num [K12_c6c4, Dscale])
    (by norm_num [K02_c6c4, Dscale]) (by norm_num [K23_c6c4, Dscale]) (by omega) hn) h8

theorem c6c4_beats_balogh_lidicky_from_74 (n : ℕ) (hn : 74 ≤ n) :
    finiteUB lam_c6c4 K12_c6c4 K02_c6c4 K23_c6c4 n < 11 / 160 := by
  have h74 : finiteUB lam_c6c4 K12_c6c4 K02_c6c4 K23_c6c4 74 < 11 / 160 := by
    norm_num [finiteUB, lam_c6c4, K12_c6c4, K02_c6c4, K23_c6c4, Dscale]
  exact lt_of_le_of_lt (finiteUB_antitone _ _ _ _ (by norm_num [K12_c6c4, Dscale])
    (by norm_num [K02_c6c4, Dscale]) (by norm_num [K23_c6c4, Dscale]) (by omega) hn) h74

theorem c6c4_beats_one_16_from_319 (n : ℕ) (hn : 319 ≤ n) :
    finiteUB lam_c6c4 K12_c6c4 K02_c6c4 K23_c6c4 n < 1 / 16 := by
  have h319 : finiteUB lam_c6c4 K12_c6c4 K02_c6c4 K23_c6c4 319 < 1 / 16 := by
    norm_num [finiteUB, lam_c6c4, K12_c6c4, K02_c6c4, K23_c6c4, Dscale]
  exact lt_of_le_of_lt (finiteUB_antitone _ _ _ _ (by norm_num [K12_c6c4, Dscale])
    (by norm_num [K02_c6c4, Dscale]) (by norm_num [K23_c6c4, Dscale]) (by omega) hn) h319

/-! ### Certificate 2: `δ(Q_n, C_4, Q_3)` -/

def lam_c4q3 : ℚ := 737762249 / 1600000000
def M_out_c4q3 : ℚ := 2468175784 / L3D
def M_mid_c4q3 : ℚ := 3158958100 / L3D
def M_flag_c4q3 : ℕ → ℚ
  | 1 => 5553612336 / L3D
  | 2 => 5818734880 / L3D
  | 3 => 6083857424 / L3D
  | 4 => 6384892912 / L3D
  | _ => 0
def K12_c4q3 : ℚ := 142198245 / Dscale
def K02_c4q3 : ℚ := 3485705 / Dscale
def K23_c4q3 : ℚ := 76183094 / Dscale

def tail_c4q3 (mf me : ℕ) : ℚ :=
  (((8 - mf - me : ℕ) : ℚ) * M_out_c4q3 + (mf : ℚ) * M_flag_c4q3 mf + (me : ℚ) * M_mid_c4q3) / 8

theorem c4q3_all_15_tails_le :
    ∀ mf : Fin 5, ∀ me : Fin 5, mf.val + me.val ≤ 4 → tail_c4q3 mf.val me.val ≤ lam_c4q3 := by
  intro mf me hle
  fin_cases mf <;> fin_cases me <;>
    simp_all only [tail_c4q3, M_out_c4q3, M_mid_c4q3, M_flag_c4q3, lam_c4q3, L3D] <;>
    try omega
  all_goals norm_num

theorem c4q3_headline_bounds :
    lam_c4q3 < 4612 / 10000 ∧ lam_c4q3 < 1 / 2 ∧ lam_c4q3 < 2 / 3 := by
  norm_num [lam_c4q3]

theorem c4q3_beats_abot_two_thirds_from_14 (n : ℕ) (hn : 14 ≤ n) :
    finiteUB lam_c4q3 K12_c4q3 K02_c4q3 K23_c4q3 n < 2 / 3 := by
  have h14 : finiteUB lam_c4q3 K12_c4q3 K02_c4q3 K23_c4q3 14 < 2 / 3 := by
    norm_num [finiteUB, lam_c4q3, K12_c4q3, K02_c4q3, K23_c4q3, Dscale]
  exact lt_of_le_of_lt (finiteUB_antitone _ _ _ _ (by norm_num [K12_c4q3, Dscale])
    (by norm_num [K02_c4q3, Dscale]) (by norm_num [K23_c4q3, Dscale]) (by omega) hn) h14

theorem c4q3_beats_one_half_from_63 (n : ℕ) (hn : 63 ≤ n) :
    finiteUB lam_c4q3 K12_c4q3 K02_c4q3 K23_c4q3 n < 1 / 2 := by
  have h63 : finiteUB lam_c4q3 K12_c4q3 K02_c4q3 K23_c4q3 63 < 1 / 2 := by
    norm_num [finiteUB, lam_c4q3, K12_c4q3, K02_c4q3, K23_c4q3, Dscale]
  exact lt_of_le_of_lt (finiteUB_antitone _ _ _ _ (by norm_num [K12_c4q3, Dscale])
    (by norm_num [K02_c4q3, Dscale]) (by norm_num [K23_c4q3, Dscale]) (by omega) hn) h63

/-! ### Certificate 3: `δ(Q_n, C_6, Q_3)` -/

def lam_c6q3 : ℚ := 8530839 / 25000000
def M_out_c6q3 : ℚ := 1455029132 / L3D
def M_mid_c6q3 : ℚ := 2072626744 / L3D
def M_flag_c6q3 : ℕ → ℚ
  | 1 => 4380838864 / L3D
  | 2 => 4619280672 / L3D
  | 3 => 4857722480 / L3D
  | 4 => 5096521248 / L3D
  | _ => 0
def K12_c6q3 : ℚ := 150027730 / Dscale
def K02_c6q3 : ℚ := 354557 / Dscale
def K23_c6q3 : ℚ := 65716674 / Dscale

def tail_c6q3 (mf me : ℕ) : ℚ :=
  (((8 - mf - me : ℕ) : ℚ) * M_out_c6q3 + (mf : ℚ) * M_flag_c6q3 mf + (me : ℚ) * M_mid_c6q3) / 8

theorem c6q3_all_15_tails_le :
    ∀ mf : Fin 5, ∀ me : Fin 5, mf.val + me.val ≤ 4 → tail_c6q3 mf.val me.val ≤ lam_c6q3 := by
  intro mf me hle
  fin_cases mf <;> fin_cases me <;>
    simp_all only [tail_c6q3, M_out_c6q3, M_mid_c6q3, M_flag_c6q3, lam_c6q3, L3D] <;>
    try omega
  all_goals norm_num

theorem c6q3_headline_bounds :
    lam_c6q3 < 3413 / 10000 ∧ lam_c6q3 < 7 / 20 ∧ (25 / 128 : ℚ) < lam_c6q3 := by
  norm_num [lam_c6q3]

theorem c6q3_beats_one_half_from_17 (n : ℕ) (hn : 17 ≤ n) :
    finiteUB lam_c6q3 K12_c6q3 K02_c6q3 K23_c6q3 n < 1 / 2 := by
  have h17 : finiteUB lam_c6q3 K12_c6q3 K02_c6q3 K23_c6q3 17 < 1 / 2 := by
    norm_num [finiteUB, lam_c6q3, K12_c6q3, K02_c6q3, K23_c6q3, Dscale]
  exact lt_of_le_of_lt (finiteUB_antitone _ _ _ _ (by norm_num [K12_c6q3, Dscale])
    (by norm_num [K02_c6q3, Dscale]) (by norm_num [K23_c6q3, Dscale]) (by omega) hn) h17

theorem c6q3_beats_seven_20_from_251 (n : ℕ) (hn : 251 ≤ n) :
    finiteUB lam_c6q3 K12_c6q3 K02_c6q3 K23_c6q3 n < 7 / 20 := by
  have h251 : finiteUB lam_c6q3 K12_c6q3 K02_c6q3 K23_c6q3 251 < 7 / 20 := by
    norm_num [finiteUB, lam_c6q3, K12_c6q3, K02_c6q3, K23_c6q3, Dscale]
  exact lt_of_le_of_lt (finiteUB_antitone _ _ _ _ (by norm_num [K12_c6q3, Dscale])
    (by norm_num [K02_c6q3, Dscale]) (by norm_num [K23_c6q3, Dscale]) (by omega) hn) h251

end HypercubeGenTuran
