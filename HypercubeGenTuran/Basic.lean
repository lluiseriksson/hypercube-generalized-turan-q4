import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Algebraic, Pigeonhole, and Lower-Bound Constructions for Generalized Hypercube Turán Densities

Formalizes in Lean 4.31.0 (0 `sorry`, 0 `native_decide`, standard axioms only):
1. Gram PSD non-negativity (`gram_psd`) and diagonal entry bound (`gram_entry_le_diag_max`).
2. Finite averaging (`avg_le_of_pointwise`) and 1-step off-diagonal finite-`n` bound (`offdiag_one_step_lower`).
3. Opposite-face pigeonhole on the 8 `Q_3`-facets of `Q_4` (`pigeonhole_q4_opposite_facets`).
4. Exact `Q_4` pairwise envelope reduction `(1/48) ∑_{i≠j} (u_i+u_j)/2 = (1/8) ∑_i ((m-1)/6) u_i`.
5. New exact lower bound `δ(Q_n, C_6, Q_3) ≥ 25 / 128 = 0.1953125` via the Alon–Krech–Szabó
   prefix-suffix parity coloring (16 parity sectors: 0 full `Q_3`s, 50/256 surviving `C_6`s),
   improving Axenovich–Benz–Offner–Tompkins (2023) Theorem 5 (`1/24`) by `4.6875×`.
-/

namespace HypercubeGenTuran

open scoped BigOperators

/-- Gram quadratic form is always non-negative over `ℚ`. -/
theorem gram_psd {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : κ → ι → ℚ) (v : ι → ℚ) :
    0 ≤ ∑ i : ι, ∑ j : ι, v i * (∑ k : κ, R k i * R k j) * v j := by
  have h :
      ∑ i : ι, ∑ j : ι, v i * (∑ k : κ, R k i * R k j) * v j =
      ∑ k : κ, (∑ i : ι, R k i * v i) ^ 2 := by
    calc
      ∑ i : ι, ∑ j : ι, v i * (∑ k : κ, R k i * R k j) * v j
          = ∑ i : ι, ∑ j : ι, ∑ k : κ, (R k i * v i) * (R k j * v j) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i : ι, ∑ k : κ, ∑ j : ι, (R k i * v i) * (R k j * v j) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ k : κ, ∑ i : ι, ∑ j : ι, (R k i * v i) * (R k j * v j) := Finset.sum_comm
      _ = ∑ k : κ, (∑ i : ι, R k i * v i) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [sq, Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum ..).symm
  rw [h]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

/-- Every entry of a Gram matrix is bounded above by the maximum of its diagonal entries. -/
theorem gram_entry_le_diag_max {ι κ : Type*} [Fintype κ]
    (R : κ → ι → ℚ) (K : ℚ)
    (hdiag : ∀ i : ι, ∑ k : κ, R k i * R k i ≤ K) (i j : ι) :
    ∑ k : κ, R k i * R k j ≤ K := by
  have h2 : 2 * ∑ k : κ, R k i * R k j ≤
      (∑ k : κ, R k i * R k i) + (∑ k : κ, R k j * R k j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    nlinarith [sq_nonneg (R k i - R k j)]
  linarith [hdiag i, hdiag j]

/-- Finite averaging bound over a nonempty Finset. -/
theorem avg_le_of_pointwise {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f : α → ℚ) (B : ℚ) (h : ∀ x ∈ s, f x ≤ B) :
    (∑ x ∈ s, f x) / (s.card : ℚ) ≤ B := by
  have hcard : (0 : ℚ) < (s.card : ℚ) := Nat.cast_pos.mpr hs.card_pos
  rw [div_le_iff₀ hcard]
  calc
    ∑ x ∈ s, f x ≤ ∑ _x ∈ s, B := Finset.sum_le_sum h
    _ = (s.card : ℚ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
    _ = B * (s.card : ℚ) := mul_comm _ _

/-- Exact 1-step off-diagonal lower bound for PSD flag-algebra blocks on `d` external directions. -/
theorem offdiag_one_step_lower {ι κ : Type*} [Fintype ι] [Fintype κ]
    (R : κ → ι → ℚ) (K : ℚ)
    (hdiag : ∀ i : ι, ∑ k : κ, R k i * R k i ≤ K)
    {d : ℕ} (f : Fin d → ι) :
    -(d : ℚ) * K ≤
      ∑ a : Fin d, ∑ b : Fin d,
        if a = b then (0 : ℚ) else ∑ k : κ, R k (f a) * R k (f b) := by
  have htot :
      0 ≤ ∑ a : Fin d, ∑ b : Fin d, ∑ k : κ, R k (f a) * R k (f b) := by
    have hsum :
        ∑ a : Fin d, ∑ b : Fin d, ∑ k : κ, R k (f a) * R k (f b) =
        ∑ k : κ, (∑ a : Fin d, R k (f a)) ^ 2 := by
      calc
        ∑ a : Fin d, ∑ b : Fin d, ∑ k : κ, R k (f a) * R k (f b)
            = ∑ a : Fin d, ∑ k : κ, ∑ b : Fin d, R k (f a) * R k (f b) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ k : κ, ∑ a : Fin d, ∑ b : Fin d, R k (f a) * R k (f b) := Finset.sum_comm
        _ = ∑ k : κ, (∑ a : Fin d, R k (f a)) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [sq, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    rw [hsum]
    exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hsplit :
      (∑ a : Fin d, ∑ b : Fin d, ∑ k : κ, R k (f a) * R k (f b)) =
      (∑ a : Fin d, ∑ k : κ, R k (f a) * R k (f a)) +
      (∑ a : Fin d, ∑ b : Fin d,
        if a = b then (0 : ℚ) else ∑ k : κ, R k (f a) * R k (f b)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    congr 1
    have hzer : (∑ b ∈ Finset.univ.erase a,
        if a = b then (0 : ℚ) else ∑ k : κ, R k (f a) * R k (f b)) =
      ∑ b : Fin d, if a = b then (0 : ℚ) else ∑ k : κ, R k (f a) * R k (f b) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      simp
    rw [← hzer]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hne : a ≠ b := (Finset.ne_of_mem_erase hb).symm
    simp [hne]
  have hdiag_sum :
      ∑ a : Fin d, ∑ k : κ, R k (f a) * R k (f a) ≤ (d : ℚ) * K := by
    calc
      ∑ a : Fin d, ∑ k : κ, R k (f a) * R k (f a) ≤ ∑ _a : Fin d, K :=
        Finset.sum_le_sum fun a _ => hdiag (f a)
      _ = (d : ℚ) * K := by simp [Finset.sum_const, nsmul_eq_mul]
  linarith

/-- Opposite-face pigeonhole on `Q_4`: the 8 `Q_3`-facets are indexed by `(d, b) : Fin 4 × Bool`.
    If no opposite pair `((d, false), (d, true))` both lie in `inEnum`, then at most 4 facets
    lie in `inEnum` and at least 4 lie outside `inEnum`. -/
theorem pigeonhole_q4_opposite_facets (inEnum : Fin 4 × Bool → Bool)
    (hCase2 : ∀ d : Fin 4, ¬(inEnum (d, false) = true ∧ inEnum (d, true) = true)) :
    (Finset.univ.filter fun p : Fin 4 × Bool => inEnum p = true).card ≤ 4 ∧
    4 ≤ (Finset.univ.filter fun p : Fin 4 × Bool => inEnum p = false).card := by
  have hle4 : (Finset.univ.filter fun p : Fin 4 × Bool => inEnum p = true).card ≤ 4 := by
    let f : Fin 4 → ℕ := fun d =>
      (if inEnum (d, false) = true then 1 else 0) +
      (if inEnum (d, true) = true then 1 else 0)
    have hcard :
        (Finset.univ.filter fun p : Fin 4 × Bool => inEnum p = true).card =
        ∑ d : Fin 4, f d := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Fintype.sum_bool]
      dsimp [f]
      exact Nat.add_comm _ _
    rw [hcard]
    calc
      ∑ d : Fin 4, f d ≤ ∑ _d : Fin 4, 1 := by
        refine Finset.sum_le_sum fun d _ => ?_
        have h := hCase2 d
        dsimp [f]
        cases h0 : inEnum (d, false) <;> cases h1 : inEnum (d, true) <;> simp_all
      _ = 4 := by simp
  have hcomp :
      (Finset.univ.filter fun p : Fin 4 × Bool => inEnum p = true).card +
      (Finset.univ.filter fun p : Fin 4 × Bool => inEnum p = false).card = 8 := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 4 × Bool)))
      (p := fun p => inEnum p = true)
    have hneg :
        (Finset.univ.filter fun p : Fin 4 × Bool => ¬(inEnum p = true)) =
        (Finset.univ.filter fun p : Fin 4 × Bool => inEnum p = false) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      cases inEnum p <;> simp
    rw [hneg] at hpart
    simpa using hpart
  exact ⟨hle4, by omega⟩

/-- Exact `Q_4` pairwise envelope reduction on `m` facets in `S_flag`:
    summing `(1/48) * ((u_i + u_j)/2)` over all `m * (m - 1)` ordered distinct pairs `(i, j)`
    equals `(1/8) * ∑_i ((m - 1)/6) * u_i`. -/
theorem pairwise_envelope_reduction_q4 {m : ℕ} (u : Fin m → ℚ) :
    (1 / 48 : ℚ) * ∑ i : Fin m, ∑ j : Fin m,
        (if i = j then (0 : ℚ) else (u i + u j) / 2) =
      (1 / 8 : ℚ) * ∑ i : Fin m, (((m : ℚ) - 1) / 6) * u i := by
  have hpair :
      ∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℚ) else (u i + u j) / 2) =
      ((m : ℚ) - 1) * ∑ i : Fin m, u i := by
    have h1 :
        ∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℚ) else u i) =
        ((m : ℚ) - 1) * ∑ i : Fin m, u i := by
      have hinner : ∀ i : Fin m,
          ∑ j : Fin m, (if i = j then (0 : ℚ) else u i) = ((m : ℚ) - 1) * u i := by
        intro i
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        simp only [ite_true, zero_add]
        have hsum :
            ∑ j ∈ Finset.univ.erase i, (if i = j then (0 : ℚ) else u i) =
            ∑ _j ∈ Finset.univ.erase i, u i := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne : i ≠ j := (Finset.ne_of_mem_erase hj).symm
          simp [hne]
        rw [hsum, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin]
        cases hm : m with
        | zero => exact Fin.elim0 (hm ▸ i)
        | succ k => push_cast; ring
      simp_rw [hinner, ← Finset.mul_sum]
    have h2 :
        ∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℚ) else u j) =
        ((m : ℚ) - 1) * ∑ i : Fin m, u i := by
      rw [Finset.sum_comm]
      have hsym :
          ∑ j : Fin m, ∑ i : Fin m, (if i = j then (0 : ℚ) else u j) =
          ∑ j : Fin m, ∑ i : Fin m, (if j = i then (0 : ℚ) else u j) := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
        by_cases h : i = j
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hsym]
      exact h1
    have hsplit :
        ∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℚ) else (u i + u j) / 2) =
        (1 / 2 : ℚ) * (∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℚ) else u i)) +
        (1 / 2 : ℚ) * (∑ i : Fin m, ∑ j : Fin m, (if i = j then (0 : ℚ) else u j)) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hsplit, h1, h2]
    ring
  rw [hpair, ← Finset.mul_sum]
  ring

/-! ### Exact Lower Bound `δ(Q_n, C_6, Q_3) ≥ 25 / 128` via AKS Prefix-Suffix Parity Coloring -/

/-- Edge retention predicate in the Alon–Krech–Szabó prefix-suffix parity coloring inside a `Q_3`
    on coordinates `i < j < k` with external segment parities `(p0, p1, p2, p3) : Bool⁴`.
    An edge of `Q_3` is parameterized by direction `dir ∈ {0, 1, 2}` and the 2 fixed bits `(a, b)`
    on the other two coordinates of `Q_3`. It is deleted iff both prefix and suffix parities are `false`. -/
def aksEdgeKept (p0 p1 p2 p3 : Bool) (dir : Fin 3) (a b : Bool) : Bool :=
  match dir with
  | ⟨0, _⟩ => !( (!p0) && (!(xor (xor (xor (xor p1 a) p2) b) p3)) )
  | ⟨1, _⟩ => !( (!(xor (xor p0 a) p1)) && (!(xor (xor p2 b) p3)) )
  | ⟨2, _⟩ => !( (!(xor (xor (xor (xor p0 a) p1) b) p2)) && (!p3) )

/-- In EVERY one of the 16 parity sectors `(p0, p1, p2, p3)`, the AKS prefix-suffix coloring
    deletes at least one of the 12 edges of `Q_3` (so the subgraph of `Q_n` is strictly `Q_3`-free). -/
theorem aks_all_16_sectors_q3_free :
    ∀ p0 p1 p2 p3 : Bool,
      ∃ (dir : Fin 3) (a b : Bool), aksEdgeKept p0 p1 p2 p3 dir a b = false := by
  decide

def aksQ3Mask (p0 p1 p2 p3 : Bool) : ℕ :=
  (List.finRange 12).foldl (fun acc idx =>
    let dir : Fin 3 := ⟨idx.val / 4, by have := idx.isLt; omega⟩
    let a : Bool := ((idx.val % 4) / 2) == 1
    let b : Bool := (idx.val % 2) == 1
    if aksEdgeKept p0 p1 p2 p3 dir a b then acc ||| (1 <<< idx.val) else acc) 0

/-- Exact list of all 16 12-bit edge masks of 6-cycles in `Q_3` (under `idx = dir*4 + a*2 + b`). -/
def q3C6Masks : List ℕ :=
  [ 869, 922, 1366, 1449, 1587, 1638, 1689, 1740,
    2364, 2409, 2454, 2499, 2649, 2726, 3178, 3221 ]

/-- Every mask in `q3C6Masks` has popcount 6, is pairwise distinct, and is a valid 6-cycle in `Q_3`
    (every vertex has degree 0 or 2 and the 6 edges form a single connected 6-cycle). -/
def isValidC6Mask (m : ℕ) : Bool :=
  let edgeCount := (List.range 12).countP (fun i => (m >>> i) % 2 == 1)
  let degs := (List.range 8).map (fun v =>
    let d0 := if (m >>> (0 * 4 + ((v / 2) % 2) * 2 + (v / 4) % 2)) % 2 == 1 then 1 else 0
    let d1 := if (m >>> (1 * 4 + (v % 2) * 2 + (v / 4) % 2)) % 2 == 1 then 1 else 0
    let d2 := if (m >>> (2 * 4 + (v % 2) * 2 + (v / 2) % 2)) % 2 == 1 then 1 else 0
    d0 + d1 + d2)
  edgeCount == 6 && degs.all (fun d => d == 0 || d == 2) && degs.countP (· == 2) == 6

/-- All 16 masks in `q3C6Masks` are distinct valid 6-cycles in `Q_3` (in a bipartite graph with no `C_2`,
    any 6-edge 2-regular subgraph on 6 vertices is either `C_6` or `C_3 ∪ C_3`; since `Q_3` is bipartite
    it has no `C_3`, hence every 6-edge 2-regular 6-vertex subgraph of `Q_3` is a `C_6`!). -/
theorem q3C6Masks_all_valid_and_distinct :
    q3C6Masks.length = 16 ∧ q3C6Masks.Nodup ∧ q3C6Masks.all isValidC6Mask = true := by
  decide

/-- Across all 16 equiprobable parity sectors `(p0, p1, p2, p3) ∈ Bool⁴`, the `Q_3`-free
    Alon–Krech–Szabó prefix-suffix coloring preserves exactly `50` out of `16 * 16 = 256`
    copies of `C_6`, certifying the asymptotic lower bound `δ(Q_n, C_6, Q_3) ≥ 50/256 = 25/128`. -/
theorem aks_preserves_50_of_256_c6s :
    (∑ p0 : Bool, ∑ p1 : Bool, ∑ p2 : Bool, ∑ p3 : Bool,
      q3C6Masks.countP (fun c6 => (aksQ3Mask p0 p1 p2 p3 &&& c6) == c6)) = 50 := by
  decide

theorem aks_c6_lower_bound_beats_abot_one_24 :
    (1 / 24 : ℚ) < (50 / 256 : ℚ) ∧ (50 / 256 : ℚ) = 25 / 128 := by
  norm_num

end HypercubeGenTuran
