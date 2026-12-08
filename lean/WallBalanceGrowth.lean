/-
WallBalanceGrowth.lean  (WallBalance v1.1, 12-07-2026; v1.0 content unchanged, growth_transfer_rev and growth_equiv appended)

Bridge identities of the claim "RH is the balance of the wall law"
(CLAIM_rh-wall-balance_v1.0_12-07-2026.md, PROOF_round1_rh-wall-balance_v1.0_12-07-2026.md).

Wing seat: n = 6k + f with f = +1 or -1.  A prime block r closes n when r ∣ n.
Wall sign: 0 if some block closes n twice (r^2 ∣ n), else (-1)^(number of closing blocks).
W x : wall balance on the two wings up to x.   M x : whole-line balance up to x.

All sums run over integers 1 ≤ n ≤ x.  For a real argument x ≥ 1 every sum depends on x only
through ⌊x⌋, and ⌊⌊x⌋ / d⌋ = ⌊x / d⌋ for a positive integer d, so the statements below for
natural x with natural-number division `x / d` are exactly the real-x statements of the claim.
-/
import Mathlib

open ArithmeticFunction Finset

namespace WallBalance

/-- Wing seat: `n % 6 = 1` (seat `6k+1`) or `n % 6 = 5` (seat `6k-1`). Used for `n ≥ 1`. -/
def isWing (n : ℕ) : Prop := n % 6 = 1 ∨ n % 6 = 5

instance : DecidablePred isWing := fun n => by unfold isWing; infer_instance

/-- Wall sign of a seat. -/
def wallSign (n : ℕ) : ℤ := moebius n

open Classical in
/-- The wall sign is the closing-blocks count: 0 if a block closes `n` twice, else
`(-1)^(number of distinct blocks closing n)`. -/
theorem wallSign_eq (n : ℕ) :
    wallSign n = if ∃ r, r.Prime ∧ r ^ 2 ∣ n then 0 else (-1) ^ n.primeFactors.card := by
  split_ifs with h
  · obtain ⟨r, hr, hd⟩ := h
    apply moebius_eq_zero_of_not_squarefree
    intro hs
    exact Nat.squarefree_iff_prime_squarefree.1 hs r hr (by rwa [pow_two] at hd)
  · have hs : Squarefree n :=
      Nat.squarefree_iff_prime_squarefree.2 (fun r hr hd => h ⟨r, hr, by rwa [pow_two]⟩)
    have h0 : n ≠ 0 := hs.ne_zero
    rw [wallSign, moebius_apply_of_squarefree hs,
      ← (cardDistinctFactors_eq_cardFactors_iff_squarefree h0).2 hs,
      cardDistinctFactors_apply, Nat.primeFactors, List.card_toFinset]

/-- Wall law: a prime block `r = 6 kr + fr` (`r ≥ 5`, `fr = ±1`) closes the seat `6k + f`
(`f = ±1`) exactly when `k ≡ f * fr * kr (mod r)`. -/
theorem wall_law (r : ℕ) (hr : r.Prime) (hr5 : 5 ≤ r) (kr fr k f : ℤ)
    (hfr : fr = 1 ∨ fr = -1) (hf : f = 1 ∨ f = -1) (hrep : (r : ℤ) = 6 * kr + fr) :
    (r : ℤ) ∣ 6 * k + f ↔ k ≡ f * fr * kr [ZMOD r] := by
  have hp : Prime (r : ℤ) := Nat.prime_iff_prime_int.1 hr
  have e : 6 * k + f = 6 * (k - f * fr * kr) + (r : ℤ) * (f * fr) := by
    rw [hrep]; rcases hfr with rfl | rfl <;> rcases hf with rfl | rfl <;> ring
  have h6 : ¬ (r : ℤ) ∣ 6 := by
    intro h
    have h' : r ∣ 6 := by exact_mod_cast h
    have : r ≤ 6 := Nat.le_of_dvd (by norm_num) h'
    interval_cases r
    all_goals omega
  rw [e, dvd_add_left (dvd_mul_right _ _), Int.modEq_iff_dvd, dvd_sub_comm]
  constructor
  · intro h; exact (hp.dvd_or_dvd h).resolve_left h6
  · intro h; exact dvd_mul_of_dvd_right h 6

/-- Wall balance on the two wings. -/
def W (x : ℕ) : ℤ := ∑ n ∈ (Icc 1 x).filter isWing, wallSign n

/-- Whole-line balance. -/
def M (x : ℕ) : ℤ := ∑ n ∈ Icc 1 x, (moebius n : ℤ)

/-! ### Seat-by-seat facts -/

/-- Wing-restricted sign. -/
def g (m : ℕ) : ℤ := if isWing m then (moebius m : ℤ) else 0

lemma g_of {m : ℕ} (h : isWing m) : g m = moebius m := by simp [g, h]
lemma g_of_not {m : ℕ} (h : ¬ isWing m) : g m = 0 := by simp [g, h]

lemma mu_two_mul {m : ℕ} (h : m % 2 = 1) : (moebius (2 * m) : ℤ) = - moebius m := by
  have hc : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  rw [isMultiplicative_moebius.map_mul_of_coprime hc, moebius_apply_prime Nat.prime_two]; ring

lemma mu_three_mul {m : ℕ} (h : m % 3 ≠ 0) : (moebius (3 * m) : ℤ) = - moebius m := by
  have hc : Nat.Coprime 3 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 (by omega)
  rw [isMultiplicative_moebius.map_mul_of_coprime hc, moebius_apply_prime Nat.prime_three]; ring

lemma mu_zero_of {n p : ℕ} (hp : p.Prime) (h : n % (p * p) = 0) : (moebius n : ℤ) = 0 := by
  apply moebius_eq_zero_of_not_squarefree
  intro hs
  exact Nat.squarefree_iff_prime_squarefree.1 hs p hp (Nat.dvd_of_mod_eq_zero h)

/-- Seat-by-seat form of `wings_to_line`. -/
lemma pointwise (n : ℕ) (hn : 1 ≤ n) :
    (moebius n : ℤ) = g n - (if n % 2 = 0 then g (n / 2) else 0)
      - (if n % 3 = 0 then g (n / 3) else 0) + (if n % 6 = 0 then g (n / 6) else 0) := by
  have h6 : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5 := by omega
  rcases h6 with h | h | h | h | h | h
  · -- n = 6m
    obtain ⟨m, rfl⟩ : ∃ m, n = 6 * m := ⟨n / 6, by omega⟩
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      g_of_not (by unfold isWing; omega), g_of_not (by unfold isWing; omega),
      g_of_not (by unfold isWing; omega), show 6 * m / 6 = m by omega]
    by_cases hw : isWing m
    · unfold isWing at hw
      rw [g_of hw, show 6 * m = 2 * (3 * m) by ring, mu_two_mul (by omega),
        mu_three_mul (by omega)]; ring
    · rw [g_of_not hw]; unfold isWing at hw
      by_cases h2 : m % 2 = 0
      · rw [mu_zero_of Nat.prime_two (by omega)]; ring
      · rw [mu_zero_of Nat.prime_three (by omega)]; ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), g_of (by unfold isWing; omega)]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega),
      g_of_not (by unfold isWing; omega), show 2 * m / 2 = m by omega]
    by_cases hw : isWing m
    · rw [g_of hw]; unfold isWing at hw; rw [mu_two_mul (by omega)]; ring
    · rw [g_of_not hw]; unfold isWing at hw; rw [mu_zero_of Nat.prime_two (by omega)]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = 3 * m := ⟨n / 3, by omega⟩
    rw [if_neg (by omega), if_pos (by omega), if_neg (by omega),
      g_of_not (by unfold isWing; omega), show 3 * m / 3 = m by omega]
    by_cases hw : isWing m
    · rw [g_of hw]; unfold isWing at hw; rw [mu_three_mul (by omega)]; ring
    · rw [g_of_not hw]; unfold isWing at hw; rw [mu_zero_of Nat.prime_three (by omega)]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega),
      g_of_not (by unfold isWing; omega), show 2 * m / 2 = m by omega]
    by_cases hw : isWing m
    · rw [g_of hw]; unfold isWing at hw; rw [mu_two_mul (by omega)]; ring
    · rw [g_of_not hw]; unfold isWing at hw; rw [mu_zero_of Nat.prime_two (by omega)]; ring
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), g_of (by unfold isWing; omega)]
    ring

/-! ### Counting seats `≤ x / d` -/

lemma sum_div (f : ℕ → ℤ) (d : ℕ) (x : ℕ) :
    ∑ m ∈ Icc 1 (x / d), f m = ∑ n ∈ Icc 1 x, (if n % d = 0 then f (n / d) else 0) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ x + 1)]
    by_cases h : d ∣ x + 1
    · rw [Nat.succ_div_of_dvd h, Finset.sum_Icc_succ_top (Nat.le_add_left 1 (x / d)), ih,
        if_pos (Nat.mod_eq_zero_of_dvd h)]
    · rw [Nat.succ_div_of_not_dvd h, ih, if_neg (fun h' => h (Nat.dvd_of_mod_eq_zero h')),
        add_zero]

lemma W_eq (x : ℕ) : W x = ∑ n ∈ Icc 1 x, g n := by
  rw [W, Finset.sum_filter]; rfl

lemma W_div (x d : ℕ) :
    W (x / d) = ∑ n ∈ Icc 1 x, (if n % d = 0 then g (n / d) else 0) := by
  rw [W_eq, sum_div g d]

lemma W_zero : W 0 = 0 := by simp [W]
lemma M_zero : M 0 = 0 := by simp [M]

/-! ### Bridge (a): wings to line -/

/-- **Wings to line.** `M(x) = W(x) - W(x/2) - W(x/3) + W(x/6)`.
For real `x ≥ 1` this is the claim's (a): every term depends on `x` only through `⌊x⌋`, and
`⌊x⌋ / d` (natural division) equals `⌊x / d⌋`. -/
theorem wings_to_line (x : ℕ) : M x = W x - W (x / 2) - W (x / 3) + W (x / 6) := by
  rw [W_eq x, W_div x 2, W_div x 3, W_div x 6, M,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n hn => pointwise n ?_)
  simp only [Finset.mem_Icc] at hn; exact hn.1

/-! ### Bridge (b): line to wings -/

/-- Index set `{(a, b) : 2^a * 3^b ≤ x}` (cut out of a finite box that contains it). -/
def wallIdx (x : ℕ) : Finset (ℕ × ℕ) :=
  ((range (x + 1)) ×ˢ (range (x + 1))).filter (fun p => 2 ^ p.1 * 3 ^ p.2 ≤ x)

lemma mem_wallIdx (x : ℕ) (p : ℕ × ℕ) : p ∈ wallIdx x ↔ 2 ^ p.1 * 3 ^ p.2 ≤ x := by
  simp only [wallIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · exact fun h => h.2
  · intro h
    have h1 : p.1 < 2 ^ p.1 := Nat.lt_pow_self (by norm_num)
    have h2 : p.2 < 3 ^ p.2 := Nat.lt_pow_self (by norm_num)
    have h3 : 2 ^ p.1 ≤ 2 ^ p.1 * 3 ^ p.2 := Nat.le_mul_of_pos_right _ (by positivity)
    have h4 : 3 ^ p.2 ≤ 2 ^ p.1 * 3 ^ p.2 := Nat.le_mul_of_pos_left _ (by positivity)
    exact ⟨⟨by omega, by omega⟩, h⟩

lemma telescope (F : ℕ → ℤ) (F0 : F 0 = 0) (q : ℕ) (hq : 2 ≤ q) (z x : ℕ) (hz : z ≤ x) :
    ∑ b ∈ range (x + 1), (F (z / q ^ b) - F (z / q ^ b / q)) = F z := by
  have e : ∀ b, z / q ^ b / q = z / q ^ (b + 1) := fun b => by
    rw [Nat.div_div_eq_div_mul, pow_succ]
  simp only [e]
  rw [Finset.sum_range_sub' (fun b => F (z / q ^ b))]
  have hlt : x + 1 < q ^ (x + 1) := Nat.lt_pow_self (by omega)
  simp only [pow_zero, Nat.div_one, Nat.div_eq_of_lt (by omega : z < q ^ (x + 1)), F0, sub_zero]

/-- **Line to wings.** `W(x) = Σ_{2^a 3^b ≤ x} M(x / (2^a 3^b))` (natural-number division).
For real `x ≥ 1` this is the claim's (b), since `⌊x⌋ / d = ⌊x / d⌋` for each positive integer `d`
and `2^a 3^b ≤ x ↔ 2^a 3^b ≤ ⌊x⌋`. -/
theorem line_to_wings (x : ℕ) :
    W x = ∑ p ∈ wallIdx x, M (x / (2 ^ p.1 * 3 ^ p.2)) := by
  rw [wallIdx, Finset.sum_filter]
  have hz : ∀ p : ℕ × ℕ, (if 2 ^ p.1 * 3 ^ p.2 ≤ x then M (x / (2 ^ p.1 * 3 ^ p.2)) else 0)
      = M (x / (2 ^ p.1 * 3 ^ p.2)) := by
    intro p
    split_ifs with h
    · rfl
    · rw [Nat.div_eq_of_lt (by omega), M_zero]
  simp only [hz]
  rw [Finset.sum_product]
  set V : ℕ → ℤ := fun y => W y - W (y / 2) with hV
  have hM : ∀ y, M y = V y - V (y / 3) := by
    intro y
    simp only [hV, wings_to_line, Nat.div_div_eq_div_mul]
    ring
  have inner : ∀ a, ∑ b ∈ range (x + 1), M (x / (2 ^ a * 3 ^ b)) = V (x / 2 ^ a) := by
    intro a
    simp only [← Nat.div_div_eq_div_mul, hM]
    exact telescope V (by simp [hV]) 3 (by norm_num) (x / 2 ^ a) x (Nat.div_le_self _ _)
  simp only [inner, hV]
  exact (telescope W W_zero 2 (by norm_num) x x le_rfl).symm

/-! ### Growth transfer (wings to line) -/

/-- **Growth transfer.** If the wall balance satisfies `|W y| ≤ C y^t` for every `y ≥ 1`, then
`|M x| ≤ C (1 + 2^(-t)) (1 + 3^(-t)) x^t` for every `x ≥ 1` (`t > 0`, real powers). -/
theorem growth_transfer (C t : ℝ) (ht : 0 < t)
    (hW : ∀ y : ℕ, 1 ≤ y → |(W y : ℝ)| ≤ C * (y : ℝ) ^ t) (x : ℕ) (_hx : 1 ≤ x) :
    |(M x : ℝ)| ≤ C * (1 + (2 : ℝ) ^ (-t)) * (1 + (3 : ℝ) ^ (-t)) * (x : ℝ) ^ t := by
  have hC : 0 ≤ C := by
    have h := hW 1 le_rfl
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
    exact (abs_nonneg _).trans h
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have key : ∀ d : ℕ, 0 < d → |(W (x / d) : ℝ)| ≤ C * ((x : ℝ) ^ t * (d : ℝ) ^ (-t)) := by
    intro d hd
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hpow : ((x : ℝ) / d) ^ t = (x : ℝ) ^ t * (d : ℝ) ^ (-t) := by
      rw [Real.div_rpow hx0 hd0.le, Real.rpow_neg hd0.le, div_eq_mul_inv]
    rw [← hpow]
    by_cases h : 1 ≤ x / d
    · refine (hW _ h).trans (mul_le_mul_of_nonneg_left ?_ hC)
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_div_le) ht.le
    · rw [Nat.lt_one_iff.mp (not_le.mp h), W_zero]
      simp only [Int.cast_zero, abs_zero]
      exact mul_nonneg hC (Real.rpow_nonneg (div_nonneg hx0 hd0.le) _)
  have k1 := key 1 (by norm_num)
  have k2 := key 2 (by norm_num)
  have k3 := key 3 (by norm_num)
  have k6 := key 6 (by norm_num)
  simp only [Nat.div_one, Nat.cast_one, Real.one_rpow, mul_one] at k1
  have e6 : ((6 : ℕ) : ℝ) ^ (-t) = (2 : ℝ) ^ (-t) * (3 : ℝ) ^ (-t) := by
    rw [show ((6 : ℕ) : ℝ) = 2 * 3 by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  rw [e6] at k6
  push_cast at k2 k3
  rw [wings_to_line]
  push_cast
  have a1 := abs_le.mp k1
  have a2 := abs_le.mp k2
  have a3 := abs_le.mp k3
  have a6 := abs_le.mp k6
  have expand : C * (1 + (2 : ℝ) ^ (-t)) * (1 + (3 : ℝ) ^ (-t)) * (x : ℝ) ^ t
      = C * (x : ℝ) ^ t + C * ((x : ℝ) ^ t * (2 : ℝ) ^ (-t)) + C * ((x : ℝ) ^ t * (3 : ℝ) ^ (-t))
        + C * ((x : ℝ) ^ t * ((2 : ℝ) ^ (-t) * (3 : ℝ) ^ (-t))) := by ring
  rw [expand, abs_le]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a6.1, a6.2]


/-! ### Growth transfer (line to wings), v1.1 -/

/-- `(2^a 3^b)^(-t) = (2^(-t))^a (3^(-t))^b`. -/
lemma rpow_wall_index (t : ℝ) (a b : ℕ) :
    (((2 ^ a * 3 ^ b : ℕ) : ℝ)) ^ (-t) = ((2 : ℝ) ^ (-t)) ^ a * ((3 : ℝ) ^ (-t)) ^ b := by
  push_cast
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.rpow_pow_comm (by norm_num), Real.rpow_pow_comm (by norm_num)]

/-- Partial geometric sum bound: `Σ_{a < N} q^a ≤ (1 - q)⁻¹` for `0 ≤ q < 1`. -/
lemma geom_le (q : ℝ) (h0 : 0 ≤ q) (h1 : q < 1) (N : ℕ) :
    ∑ a ∈ range N, q ^ a ≤ (1 - q)⁻¹ := by
  have h := geom_sum_Ico_le_of_lt_one (m := 0) (n := N) h0 h1
  rwa [← Finset.range_eq_Ico, pow_zero, one_div] at h

/-- **Growth transfer, line to wings.** If `|M y| ≤ C y^t` for every `y ≥ 1`, then
`|W x| ≤ C x^t / ((1 - 2^(-t)) (1 - 3^(-t)))` for every `x ≥ 1` (`t > 0`, `C ≥ 0`, real powers). -/
theorem growth_transfer_rev (C t : ℝ) (ht : 0 < t) (hC : 0 ≤ C)
    (hM : ∀ y : ℕ, 1 ≤ y → |(M y : ℝ)| ≤ C * (y : ℝ) ^ t) (x : ℕ) (_hx : 1 ≤ x) :
    |(W x : ℝ)| ≤ C * (x : ℝ) ^ t / ((1 - (2 : ℝ) ^ (-t)) * (1 - (3 : ℝ) ^ (-t))) := by
  set r : ℝ := (2 : ℝ) ^ (-t) with hr
  set s : ℝ := (3 : ℝ) ^ (-t) with hs
  have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
  have hs0 : 0 < s := Real.rpow_pos_of_pos (by norm_num) _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hs1 : s < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hxt : 0 ≤ C * (x : ℝ) ^ t := mul_nonneg hC (Real.rpow_nonneg hx0 _)
  -- each term: argument x / (2^a 3^b) ≥ 1, bounded by C (x / (2^a 3^b))^t
  have term : ∀ p ∈ wallIdx x,
      |(M (x / (2 ^ p.1 * 3 ^ p.2)) : ℝ)| ≤ C * (x : ℝ) ^ t * (r ^ p.1 * s ^ p.2) := by
    intro p hp
    rw [mem_wallIdx] at hp
    have dpos : 0 < 2 ^ p.1 * 3 ^ p.2 := by positivity
    have hd0 : (0 : ℝ) < ((2 ^ p.1 * 3 ^ p.2 : ℕ) : ℝ) := by exact_mod_cast dpos
    have h1 : 1 ≤ x / (2 ^ p.1 * 3 ^ p.2) := (Nat.one_le_div_iff dpos).2 hp
    have hpow : ((x : ℝ) / ((2 ^ p.1 * 3 ^ p.2 : ℕ) : ℝ)) ^ t = (x : ℝ) ^ t * (r ^ p.1 * s ^ p.2) := by
      rw [Real.div_rpow hx0 hd0.le, div_eq_mul_inv, ← Real.rpow_neg hd0.le, rpow_wall_index]
    rw [mul_assoc, ← hpow]
    refine (hM _ h1).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) Nat.cast_div_le ht.le
  -- the double sum of (2^a 3^b)^(-t) is at most the product of the two geometric sums
  have box : ∑ p ∈ wallIdx x, r ^ p.1 * s ^ p.2 ≤ (1 - r)⁻¹ * (1 - s)⁻¹ := by
    calc ∑ p ∈ wallIdx x, r ^ p.1 * s ^ p.2
        ≤ ∑ p ∈ range (x + 1) ×ˢ range (x + 1), r ^ p.1 * s ^ p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = (∑ a ∈ range (x + 1), r ^ a) * (∑ b ∈ range (x + 1), s ^ b) := by
          rw [Finset.sum_product, Finset.sum_mul_sum]
      _ ≤ (1 - r)⁻¹ * (1 - s)⁻¹ :=
          (mul_le_mul_of_nonneg_right (geom_le r hr0.le hr1 _)
            (Finset.sum_nonneg (fun _ _ => by positivity))).trans
          (mul_le_mul_of_nonneg_left (geom_le s hs0.le hs1 _)
            (inv_nonneg.2 (by linarith)))
  rw [line_to_wings]
  push_cast
  calc |∑ p ∈ wallIdx x, (M (x / (2 ^ p.1 * 3 ^ p.2)) : ℝ)|
      ≤ ∑ p ∈ wallIdx x, |(M (x / (2 ^ p.1 * 3 ^ p.2)) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ wallIdx x, C * (x : ℝ) ^ t * (r ^ p.1 * s ^ p.2) := Finset.sum_le_sum term
    _ = C * (x : ℝ) ^ t * ∑ p ∈ wallIdx x, r ^ p.1 * s ^ p.2 := by rw [Finset.mul_sum]
    _ ≤ C * (x : ℝ) ^ t * ((1 - r)⁻¹ * (1 - s)⁻¹) := mul_le_mul_of_nonneg_left box hxt
    _ = C * (x : ℝ) ^ t / ((1 - r) * (1 - s)) := by rw [div_eq_mul_inv, mul_inv]

/-- A bound `|F 1| ≤ C * 1^t` forces `C ≥ 0`. -/
lemma C_nonneg_of (F : ℕ → ℤ) (C t : ℝ) (h : ∀ y : ℕ, 1 ≤ y → |(F y : ℝ)| ≤ C * (y : ℝ) ^ t) :
    0 ≤ C := by
  have h1 := h 1 le_rfl
  simp only [Nat.cast_one, Real.one_rpow, mul_one] at h1
  exact (abs_nonneg _).trans h1

/-- **Growth equivalence (c).** For `θ ≥ 0`: the line balance is `O(x^(θ+ε))` for every `ε > 0`
exactly when the wall balance on the wings is `O(x^(θ+ε))` for every `ε > 0`. -/
theorem growth_equiv (θ : ℝ) (hθ : 0 ≤ θ) :
    (∀ ε > 0, ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x → |(M x : ℝ)| ≤ C * (x : ℝ) ^ (θ + ε)) ↔
    (∀ ε > 0, ∃ C : ℝ, ∀ x : ℕ, 1 ≤ x → |(W x : ℝ)| ≤ C * (x : ℝ) ^ (θ + ε)) := by
  constructor
  · intro h ε hε
    obtain ⟨C, hC⟩ := h ε hε
    refine ⟨C / ((1 - (2 : ℝ) ^ (-(θ + ε))) * (1 - (3 : ℝ) ^ (-(θ + ε)))), fun x hx => ?_⟩
    rw [div_mul_eq_mul_div]
    exact growth_transfer_rev C (θ + ε) (by linarith) (C_nonneg_of M C _ hC) hC x hx
  · intro h ε hε
    obtain ⟨C, hC⟩ := h ε hε
    exact ⟨C * (1 + (2 : ℝ) ^ (-(θ + ε))) * (1 + (3 : ℝ) ^ (-(θ + ε))),
      growth_transfer C (θ + ε) (by linarith) hC⟩

end WallBalance

#print axioms WallBalance.wallSign_eq
#print axioms WallBalance.wall_law
#print axioms WallBalance.g_of
#print axioms WallBalance.g_of_not
#print axioms WallBalance.mu_two_mul
#print axioms WallBalance.mu_three_mul
#print axioms WallBalance.mu_zero_of
#print axioms WallBalance.pointwise
#print axioms WallBalance.sum_div
#print axioms WallBalance.W_eq
#print axioms WallBalance.W_div
#print axioms WallBalance.W_zero
#print axioms WallBalance.M_zero
#print axioms WallBalance.wings_to_line
#print axioms WallBalance.mem_wallIdx
#print axioms WallBalance.telescope
#print axioms WallBalance.line_to_wings
#print axioms WallBalance.growth_transfer
#print axioms WallBalance.rpow_wall_index
#print axioms WallBalance.geom_le
#print axioms WallBalance.growth_transfer_rev
#print axioms WallBalance.C_nonneg_of
#print axioms WallBalance.growth_equiv
