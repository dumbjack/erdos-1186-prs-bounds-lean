module

public import Mathlib

@[expose] public section

open scoped BigOperators
open Filter

namespace Erdos1186UB

/-- Breakpoints of the 12-segment PRS08 coloring, scaled by `W = 548`. -/
def W : ℕ := 548

def bp : ℕ → ℕ
  | 0 => 0
  | 1 => 28
  | 2 => 34
  | 3 => 62
  | 4 => 99
  | 5 => 158
  | 6 => 274
  | 7 => 390
  | 8 => 449
  | 9 => 486
  | 10 => 514
  | 11 => 520
  | _ => 548

def segCol (s : ℕ) : Bool := s % 2 == 1

/-- Discrete breakpoint `b n s = bp s * n / 548`. -/
def bn (n s : ℕ) : ℕ := bp s * n / W

lemma bp_mono {i j : ℕ} (h : i ≤ j) : bp i ≤ bp j := by
  have hc : (List.range 13).all (fun a => (List.range 13).all (fun b =>
      decide (a ≤ b → bp a ≤ bp b))) = true := by decide +kernel
  by_cases hi : i < 13
  · by_cases hj : j < 13
    · have h1 := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
      have h2 := List.all_eq_true.mp h1 j (List.mem_range.mpr hj)
      exact of_decide_eq_true h2 h
    · have : bp j = 548 := by unfold bp; split <;> omega
      have hle : bp i ≤ 548 := by unfold bp; split <;> omega
      omega
  · have : bp i = 548 := by unfold bp; split <;> omega
    have : bp j = 548 := by unfold bp; split <;> omega
    omega

lemma bn_zero (n : ℕ) : bn n 0 = 0 := by simp [bn, bp]
lemma bn_twelve (n : ℕ) : bn n 12 = n := by simp [bn, bp, W]
lemma bn_mono (n : ℕ) {i j : ℕ} (h : i ≤ j) : bn n i ≤ bn n j :=
  Nat.div_le_div_right (Nat.mul_le_mul_right n (bp_mono h))

/-- Segment index in `Fin 12` for `k ∈ (0, n]`. -/
def segOf (n k : ℕ) : ℕ :=
  if k ≤ bn n 1 then 0
  else if k ≤ bn n 2 then 1
  else if k ≤ bn n 3 then 2
  else if k ≤ bn n 4 then 3
  else if k ≤ bn n 5 then 4
  else if k ≤ bn n 6 then 5
  else if k ≤ bn n 7 then 6
  else if k ≤ bn n 8 then 7
  else if k ≤ bn n 9 then 8
  else if k ≤ bn n 10 then 9
  else if k ≤ bn n 11 then 10
  else 11

lemma segOf_lt (n k : ℕ) : segOf n k < 12 := by
  unfold segOf; split_ifs <;> omega

lemma mem_Ioc_segOf (n k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ n) :
    bn n (segOf n k) < k ∧ k ≤ bn n (segOf n k + 1) := by
  unfold segOf
  have hz : bn n 0 = 0 := bn_zero n
  have ht : bn n 12 = n := bn_twelve n
  have hm : ∀ i, bn n i ≤ bn n (i + 1) := fun i => bn_mono n (Nat.le_succ i)
  split_ifs <;> simp only [Nat.reduceAdd] <;> omega

/-- The PRS08 2-coloring of `ℕ`. -/
def cUB (n k : ℕ) : Bool := segCol (segOf n k)

/-- Continuous area helper: `tri2 z = (max z 0)^2` (= twice the triangle area). -/
def tri2 (z : ℤ) : ℤ := if z ≤ 0 then 0 else z * z

/-- Twice the area of `{(x, y) ∈ [x0, x1] × [y0, y1] : x + y ≤ t}`. -/
def rectTri2 (x0 x1 y0 y1 t : ℤ) : ℤ :=
  tri2 (t - x0 - y0) - tri2 (t - x1 - y0) - tri2 (t - x0 - y1) + tri2 (t - x1 - y1)

/-- Twice the area of `{(x, y) ∈ [x0, x1] × [y0, y1] : s0 ≤ x + y ≤ s1}`. -/
def stripArea2 (x0 x1 y0 y1 s0 s1 : ℤ) : ℤ :=
  rectTri2 x0 x1 y0 y1 s1 - rectTri2 x0 x1 y0 y1 s0

/-- Exact integer identity for `2 * stripArea2` sum over all monochromatic triples `(s1, s2, s3)`. -/
def totalMonoArea2 : ℤ :=
  (List.range 12).foldl (fun acc1 s1 =>
    acc1 + (List.range 12).foldl (fun acc2 s3 =>
      if s1 ≤ s3 ∧ segCol s1 == segCol s3 then
        acc2 + (List.range 12).foldl (fun acc3 s2 =>
          if segCol s2 == segCol s1 then
            let a := stripArea2 (bp s1) (bp (s1 + 1)) (bp s3) (bp (s3 + 1))
              (2 * bp s2) (2 * bp (s2 + 1))
            acc3 + (if s1 == s3 then a else 2 * a)
          else acc3) 0
      else acc2) 0) 0

/-- Verified exact equality: `totalMonoArea2 = 2 * (117 / 2192) * 2 * W^2 = 2 * 117 * 548 = 128232`.
Check: `2 * monoCount ≤ (1/2) * (sum of 2*a) / (2 * W^2) * n^2` => Wait:
`sum (if s1=s3 then a else 2*a)` = `4 * sum_{s1<=s3} area` (since `a = 2*area`, for `s1=s3` half is `area`, for `s1<s3` it's `area`).
So `totalMonoArea2 / (4 * W^2) = (sum_{s1<=s3} area) / W^2 = 2 * (117 / 2192) = 117 / 1096`!
`117 / 1096 * (4 * 548^2) = 117 * 548 * 2 = 128232`! -/
theorem totalMonoArea2_eq : totalMonoArea2 = 128232 := by
  decide +kernel

/-- Elementary 1D bound: in any interval `(a, b]`, the number of integers with a given parity
is at most `(b - a) / 2 + 1`. -/
lemma card_even_Ioc_le (a b r : ℕ) :
    ((Finset.Ioc a b).filter (fun y => y % 2 = r)).card ≤ (b - a) / 2 + 1 := by
  have hsub : ((Finset.Ioc a b).filter (fun y => y % 2 = r)).image (fun y => (y - a) / 2) ⊆
      Finset.range ((b - a) / 2 + 1) := by
    intro k hk
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
    have hy' := Finset.mem_Ioc.mp (Finset.mem_filter.mp hy).1
    exact Finset.mem_range.mpr (by omega)
  have hinj : Set.InjOn (fun y => (y - a) / 2)
      (((Finset.Ioc a b).filter (fun y => y % 2 = r)) : Set ℕ) := by
    intro x hx y hy hxy
    dsimp only at hxy
    have hx' := Finset.mem_filter.mp hx
    have hy' := Finset.mem_filter.mp hy
    have hxI := Finset.mem_Ioc.mp hx'.1
    have hyI := Finset.mem_Ioc.mp hy'.1
    omega
  calc ((Finset.Ioc a b).filter (fun y => y % 2 = r)).card
      = (((Finset.Ioc a b).filter (fun y => y % 2 = r)).image (fun y => (y - a) / 2)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range ((b - a) / 2 + 1)).card := Finset.card_le_card hsub
    _ = (b - a) / 2 + 1 := Finset.card_range _

/-- Exact 1D count of `y ∈ (y0, y1]` with `s0 < x + y ≤ s1` as a real upper bound via `max`. -/
lemma card_interval_le_real (y0 y1 lo hi : ℤ) (hy : y0 ≤ y1) :
    (((Finset.Ioc y0.toNat y1.toNat).filter (fun y : ℕ => lo < (y : ℤ) ∧ (y : ℤ) ≤ hi)).card : ℝ) ≤
      max (min (hi : ℝ) (y1 : ℝ) - max (lo : ℝ) (y0 : ℝ)) 0 := by
  set a : ℤ := max lo y0
  set b : ℤ := min hi y1
  by_cases hab : a ≤ b
  · have hsub : (Finset.Ioc y0.toNat y1.toNat).filter (fun y : ℕ => lo < (y : ℤ) ∧ (y : ℤ) ≤ hi) ⊆
        Finset.Ioc a.toNat b.toNat := by
      intro y hy'
      have ⟨hI, hlo, hhi⟩ := Finset.mem_filter.mp hy'
      have ⟨hy0, hy1⟩ := Finset.mem_Ioc.mp hI
      exact Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
    have hcard : (((Finset.Ioc y0.toNat y1.toNat).filter (fun y : ℕ => lo < (y : ℤ) ∧ (y : ℤ) ≤ hi)).card : ℝ) ≤
        ((b.toNat - a.toNat : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans_eq (Nat.card_Ioc _ _)
    have hle : ((b.toNat - a.toNat : ℕ) : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
      have hZ : ((b.toNat - a.toNat : ℕ) : ℤ) ≤ b - a := by omega
      exact_mod_cast hZ
    have habR : (a : ℝ) = max (lo : ℝ) (y0 : ℝ) := by simp [a]
    have hbbR : (b : ℝ) = min (hi : ℝ) (y1 : ℝ) := by simp [b]
    rw [habR, hbbR] at hle
    exact hcard.trans (hle.trans (le_max_left _ _))
  · have hempty : (Finset.Ioc y0.toNat y1.toNat).filter (fun y : ℕ => lo < (y : ℤ) ∧ (y : ℤ) ≤ hi) = ∅ := by
      ext y; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]
      rintro ⟨⟨h1, h2⟩, h3, h4⟩; omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    exact le_max_right _ _

/-- Continuous 1D slice antiderivative: integral of `max (min (t - x) y1 - y0) 0` for `x ∈ [x0, x1]`. -/
lemma rectTri_integral (x0 x1 y0 y1 t : ℝ) (hx : x0 ≤ x1) (hy : y0 ≤ y1) :
    ∫ x in x0..x1, max (min (t - x) y1 - y0) 0 =
      ((max (t - x0 - y0) 0) ^ 2 - (max (t - x1 - y0) 0) ^ 2 -
       (max (t - x0 - y1) 0) ^ 2 + (max (t - x1 - y1) 0) ^ 2) / 2 := by
  have hpoint : ∀ x : ℝ, max (min (t - x) y1 - y0) 0 =
      max (t - x - y0) 0 - max (t - x - y1) 0 := by
    intro x
    by_cases h1 : t - x ≤ y0
    · have h2 : t - x ≤ y1 := le_trans h1 hy
      rw [min_eq_left h2, max_eq_right (show t - x - y0 ≤ 0 by linarith),
        max_eq_right (show t - x - y1 ≤ 0 by linarith)]
      ring
    · by_cases h2 : t - x ≤ y1
      · rw [min_eq_left h2, max_eq_left (show 0 ≤ t - x - y0 by linarith),
          max_eq_right (show t - x - y1 ≤ 0 by linarith)]
        ring
      · rw [min_eq_right (le_of_not_ge h2), max_eq_left (show 0 ≤ y1 - y0 by linarith),
          max_eq_left (show 0 ≤ t - x - y0 by linarith),
          max_eq_left (show 0 ≤ t - x - y1 by linarith)]
        ring
  have hint : ∀ c : ℝ, ∫ x in x0..x1, max (c - x) 0 =
      ((max (c - x0) 0) ^ 2 - (max (c - x1) 0) ^ 2) / 2 := by
    intro c
    let F : ℝ → ℝ := fun x => -((max (c - x) 0) ^ 2) / 2
    have hderiv : ∀ x : ℝ, HasDerivAt F (max (c - x) 0) x := by
      intro x
      by_cases h : x < c
      · have hev : F =ᶠ[nhds x] fun u => -((c - u) ^ 2) / 2 := by
          filter_upwards [gt_mem_nhds h] with u hu
          simp [F, max_eq_left (show 0 ≤ c - u by linarith)]
        have hd : HasDerivAt (fun u => -((c - u) ^ 2) / 2) (c - x) x := by
          have h1 : HasDerivAt (fun u => c - u) (0 - 1) x := (hasDerivAt_const x c).sub (hasDerivAt_id x)
          have h2 : HasDerivAt (fun u => (c - u) ^ 2) (2 * (c - x) ^ (2 - 1) * (0 - 1)) x := h1.pow 2
          convert h2.neg.div_const 2 using 1; ring
        rw [max_eq_left (show 0 ≤ c - x by linarith)]
        exact hd.congr_of_eventuallyEq hev
      · by_cases heq : x = c
        · rw [heq]
          rw [max_eq_right (by linarith)]
          rw [hasDerivAt_iff_tendsto_slope]
          have hbound : ∀ u : ℝ, u ≠ c → ‖(u - c)⁻¹ • (F u - F c)‖ ≤ |u - c| / 2 := by
            intro u hune
            simp only [F, sub_self, max_self, zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div,
              sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv, abs_div, abs_neg,
              abs_pow, show |(2 : ℝ)| = 2 by norm_num]
            have hle : max (c - u) 0 ≤ |u - c| := by
              rw [max_le_iff]; constructor
              · linarith [neg_abs_le (u - c)]
              · exact abs_nonneg _
            have hsq : max (c - u) 0 ^ 2 ≤ |u - c| ^ 2 := by
              nlinarith [le_max_right (c - u) 0, hle]
            have hne : |u - c| ≠ 0 := by simpa [sub_eq_zero] using hune
            have : |u - c|⁻¹ * (max (c - u) 0 ^ 2 / 2) ≤ |u - c|⁻¹ * (|u - c| ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            have heq' : |u - c|⁻¹ * (|u - c| ^ 2 / 2) = |u - c| / 2 := by field_simp
            rw [abs_of_nonneg (le_max_right (c - u) 0)]
            exact this.trans_eq heq'
          refine squeeze_zero_norm' (by filter_upwards [self_mem_nhdsWithin] with u hu; exact hbound u hu) ?_
          have ht : Tendsto (fun u : ℝ => |u - c| / 2) (nhdsWithin c {c}ᶜ) (nhds (|c - c| / 2)) :=
            ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const 2).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          simpa using ht
        · have hgt : c < x := lt_of_le_of_ne (not_lt.mp h) (Ne.symm heq)
          have hev : F =ᶠ[nhds x] fun _ => (0 : ℝ) := by
            filter_upwards [lt_mem_nhds hgt] with u hu
            simp [F, max_eq_right (show c - u ≤ 0 by linarith)]
          rw [max_eq_right (show c - x ≤ 0 by linarith)]
          exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
    have hcont : Continuous (fun x => max (c - x) 0) :=
      (continuous_const.sub continuous_id).max continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
      (hcont.intervalIntegrable x0 x1)]
    dsimp only [F]; ring
  simp_rw [hpoint]
  have hc1 : Continuous (fun x => max (t - x - y0) 0) :=
    ((continuous_const.sub continuous_id).sub continuous_const).max continuous_const
  have hc2 : Continuous (fun x => max (t - x - y1) 0) :=
    ((continuous_const.sub continuous_id).sub continuous_const).max continuous_const
  rw [intervalIntegral.integral_sub (hc1.intervalIntegrable x0 x1) (hc2.intervalIntegrable x0 x1)]
  have e1 := hint (t - y0)
  have e2 := hint (t - y1)
  have : ∀ x : ℝ, t - x - y0 = t - y0 - x := fun x => by ring
  have : ∀ x : ℝ, t - x - y1 = t - y1 - x := fun x => by ring
  simp_rw [show ∀ x : ℝ, t - x - y0 = t - y0 - x by intro x; ring,
           show ∀ x : ℝ, t - x - y1 = t - y1 - x by intro x; ring]
  rw [e1, e2]
  ring

lemma rectTri2_cast (x0 x1 y0 y1 t : ℤ) :
    (rectTri2 x0 x1 y0 y1 t : ℝ) =
      (max ((t : ℝ) - x0 - y0) 0) ^ 2 - (max ((t : ℝ) - x1 - y0) 0) ^ 2 -
      (max ((t : ℝ) - x0 - y1) 0) ^ 2 + (max ((t : ℝ) - x1 - y1) 0) ^ 2 := by
  have ht : ∀ z : ℤ, (tri2 z : ℝ) = (max (z : ℝ) 0) ^ 2 := by
    intro z; unfold tri2
    by_cases h : z ≤ 0
    · have hr : (z : ℝ) ≤ 0 := by exact_mod_cast h
      simp [h, max_eq_right hr]
    · have hr : 0 ≤ (z : ℝ) := by exact_mod_cast (show 0 ≤ z by omega)
      simp [h, max_eq_left hr, sq]
  simp only [rectTri2, Int.cast_add, Int.cast_sub, ht]

lemma stripArea2_real_eq (x0 x1 y0 y1 s0 s1 : ℤ) (hx : x0 ≤ x1) (hy : y0 ≤ y1) (hs : s0 ≤ s1) :
    ∫ x in (x0 : ℝ)..(x1 : ℝ),
      (max (min ((s1 : ℝ) - x) (y1 : ℝ) - max ((s0 : ℝ) - x) (y0 : ℝ)) 0) =
      (stripArea2 x0 x1 y0 y1 s0 s1 : ℝ) / 2 := by
  have hpoint : ∀ x : ℝ,
      max (min ((s1 : ℝ) - x) (y1 : ℝ) - max ((s0 : ℝ) - x) (y0 : ℝ)) 0 =
        max (min ((s1 : ℝ) - x) (y1 : ℝ) - (y0 : ℝ)) 0 -
        max (min ((s0 : ℝ) - x) (y1 : ℝ) - (y0 : ℝ)) 0 := by
    intro x
    have h0 : (y0 : ℝ) ≤ (y1 : ℝ) := by exact_mod_cast hy
    have h1 : (s0 : ℝ) ≤ (s1 : ℝ) := by exact_mod_cast hs
    by_cases ha : (s0 : ℝ) - x ≤ y0
    · rw [max_eq_right ha]
      have hmin0 : min ((s0 : ℝ) - x) (y1 : ℝ) ≤ (y0 : ℝ) := (min_le_left _ _).trans ha
      rw [max_eq_right (show min ((s0 : ℝ) - x) (y1 : ℝ) - (y0 : ℝ) ≤ 0 by linarith), sub_zero]
    · rw [max_eq_left (le_of_not_ge ha)]
      by_cases hb : (s0 : ℝ) - x ≤ y1
      · rw [min_eq_left hb, max_eq_left (show 0 ≤ (s0 : ℝ) - x - (y0 : ℝ) by linarith)]
        by_cases hc : (s1 : ℝ) - x ≤ y1
        · rw [min_eq_left hc, max_eq_left (show 0 ≤ (s1 : ℝ) - x - ((s0 : ℝ) - x) by linarith),
            max_eq_left (show 0 ≤ (s1 : ℝ) - x - (y0 : ℝ) by linarith)]; ring
        · rw [min_eq_right (le_of_not_ge hc),
            max_eq_left (show 0 ≤ (y1 : ℝ) - ((s0 : ℝ) - x) by linarith),
            max_eq_left (show 0 ≤ (y1 : ℝ) - (y0 : ℝ) by linarith)]; ring
      · have h1' : (y1 : ℝ) ≤ (s1 : ℝ) - x := by linarith
        rw [min_eq_right (le_of_not_ge hb), min_eq_right h1',
          max_eq_right (show (y1 : ℝ) - ((s0 : ℝ) - x) ≤ 0 by linarith), sub_self]
  have hc : ∀ s : ℝ, Continuous (fun x => max (min (s - x) (y1 : ℝ) - (y0 : ℝ)) 0) := fun s =>
    (((continuous_const.sub continuous_id).min continuous_const).sub continuous_const).max continuous_const
  simp_rw [hpoint]
  rw [intervalIntegral.integral_sub ((hc _).intervalIntegrable _ _) ((hc _).intervalIntegrable _ _)]
  rw [rectTri_integral x0 x1 y0 y1 s1 (by exact_mod_cast hx) (by exact_mod_cast hy)]
  rw [rectTri_integral x0 x1 y0 y1 s0 (by exact_mod_cast hx) (by exact_mod_cast hy)]
  simp only [stripArea2, Int.cast_sub, rectTri2_cast]
  ring

/-- Upper bound on the number of integer points `(x, y) ∈ (x0, x1] × (y0, y1]` with
`s0 < x + y ≤ s1` and `x + y` even, bounded by `stripArea2 / 4 + 3 * (x1 - x0 + y1 - y0) + 4`. -/
lemma card_even_strip_le (x0 x1 y0 y1 s0 s1 : ℕ)
    (hx : x0 ≤ x1) (hy : y0 ≤ y1) (hs : s0 ≤ s1) :
    (((Finset.Ioc x0 x1 ×ˢ Finset.Ioc y0 y1).filter
      (fun p : ℕ × ℕ => s0 < p.1 + p.2 ∧ p.1 + p.2 ≤ s1 ∧ (p.1 + p.2) % 2 = 0)).card : ℝ) ≤
      (stripArea2 x0 x1 y0 y1 s0 s1 : ℝ) / 4 + 2 * (x1 - x0 : ℝ) + 2 := by
  let slice : ℕ → ℝ := fun x =>
    max (min ((s1 : ℝ) - (x : ℝ)) (y1 : ℝ) - max ((s0 : ℝ) - (x : ℝ)) (y0 : ℝ)) 0
  have hrow : ∀ x : ℕ,
      (((Finset.Ioc y0 y1).filter (fun y : ℕ => s0 < x + y ∧ x + y ≤ s1 ∧ (x + y) % 2 = 0)).card : ℝ) ≤
        slice x / 2 + 1 := by
    intro x
    set lo : ℤ := (s0 : ℤ) - (x : ℤ)
    set hi : ℤ := (s1 : ℤ) - (x : ℤ)
    set a : ℤ := max lo (y0 : ℤ)
    set b : ℤ := min hi (y1 : ℤ)
    by_cases hab : a ≤ b
    · have hsub : (Finset.Ioc y0 y1).filter (fun y : ℕ => s0 < x + y ∧ x + y ≤ s1 ∧ (x + y) % 2 = 0) ⊆
          (Finset.Ioc a.toNat b.toNat).filter (fun y : ℕ => y % 2 = x % 2) := by
        intro y hy'
        have ⟨hI, h1, h2, h3⟩ := Finset.mem_filter.mp hy'
        have ⟨hy0, hy1⟩ := Finset.mem_Ioc.mp hI
        refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
      have hcard : ((Finset.Ioc y0 y1).filter (fun y : ℕ => s0 < x + y ∧ x + y ≤ s1 ∧ (x + y) % 2 = 0)).card ≤
          (b.toNat - a.toNat) / 2 + 1 :=
        (Finset.card_le_card hsub).trans (card_even_Ioc_le a.toNat b.toNat (x % 2))
      have hdiv : (((b.toNat - a.toNat) / 2 : ℕ) : ℝ) ≤ ((b.toNat - a.toNat : ℕ) : ℝ) / 2 := by
        have := Nat.div_mul_le_self (b.toNat - a.toNat) 2
        have : (((b.toNat - a.toNat) / 2 : ℕ) : ℝ) * 2 ≤ ((b.toNat - a.toNat : ℕ) : ℝ) := by
          exact_mod_cast this
        linarith
      have hba : ((b.toNat - a.toNat : ℕ) : ℝ) ≤ slice x := by
        have hba' : ((b.toNat - a.toNat : ℕ) : ℝ) ≤ (b : ℝ) - (a : ℝ) := by
          have ha0 : 0 ≤ (y0 : ℤ) := Int.natCast_nonneg y0
          have ha_nn : 0 ≤ a := le_trans ha0 (le_max_right _ _)
          have hb_nn : 0 ≤ b := le_trans ha_nn hab
          have : ((b.toNat - a.toNat : ℕ) : ℤ) = b - a := by
            rw [Nat.cast_sub (by omega)]
            simp [Int.toNat_of_nonneg ha_nn, Int.toNat_of_nonneg hb_nn]
          exact_mod_cast this.le
        have hsx : (b : ℝ) - (a : ℝ) ≤ slice x := by
          dsimp only [slice, a, b, lo, hi]
          push_cast
          exact le_max_left _ _
        exact hba'.trans hsx
      have : (((Finset.Ioc y0 y1).filter (fun y : ℕ => s0 < x + y ∧ x + y ≤ s1 ∧ (x + y) % 2 = 0)).card : ℝ) ≤
          (((b.toNat - a.toNat) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
      linarith
    · have hempty : (Finset.Ioc y0 y1).filter (fun y : ℕ => s0 < x + y ∧ x + y ≤ s1 ∧ (x + y) % 2 = 0) = ∅ := by
        ext y; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]
        rintro ⟨⟨h1, h2⟩, h3, h4, _⟩; omega
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ slice x := le_max_right _ _
      linarith
  let f : ℝ → ℝ := fun u => max (min ((s1 : ℝ) - u) (y1 : ℝ) - max ((s0 : ℝ) - u) (y0 : ℝ)) 0
  have hlip : ∀ x u : ℝ, f x ≤ f u + 2 * |x - u| := by
    intro x u
    dsimp only [f]
    have hm1 : min ((s1 : ℝ) - x) (y1 : ℝ) ≤ min ((s1 : ℝ) - u) (y1 : ℝ) + |x - u| := by
      have : (s1 : ℝ) - x ≤ (s1 : ℝ) - u + |x - u| := by linarith [neg_abs_le (x - u)]
      have h0 : 0 ≤ |x - u| := abs_nonneg _
      by_cases h : (s1 : ℝ) - u ≤ (y1 : ℝ)
      · rw [min_eq_left h]; exact (min_le_left _ _).trans this
      · rw [min_eq_right (le_of_not_ge h)]; exact (min_le_right _ _).trans (by linarith)
    have hm2 : max ((s0 : ℝ) - u) (y0 : ℝ) ≤ max ((s0 : ℝ) - x) (y0 : ℝ) + |x - u| := by
      have : (s0 : ℝ) - u ≤ (s0 : ℝ) - x + |x - u| := by linarith [le_abs_self (x - u)]
      have h0 : 0 ≤ |x - u| := abs_nonneg _
      exact max_le (by linarith [le_max_left ((s0 : ℝ) - x) (y0 : ℝ)])
        (by linarith [le_max_right ((s0 : ℝ) - x) (y0 : ℝ)])
    have hdiff : min ((s1 : ℝ) - x) (y1 : ℝ) - max ((s0 : ℝ) - x) (y0 : ℝ) ≤
        min ((s1 : ℝ) - u) (y1 : ℝ) - max ((s0 : ℝ) - u) (y0 : ℝ) + 2 * |x - u| := by
      linarith
    exact max_le (by linarith [le_max_left (min ((s1 : ℝ) - u) (y1 : ℝ) - max ((s0 : ℝ) - u) (y0 : ℝ)) 0])
      (by linarith [le_max_right (min ((s1 : ℝ) - u) (y1 : ℝ) - max ((s0 : ℝ) - u) (y0 : ℝ)) 0, abs_nonneg (x - u)])
  -- Sum over x ∈ Ioc x0 x1 using unit-interval integral comparison!
  have hsum_le_int : ∑ x ∈ Finset.Ioc x0 x1, slice x ≤
      (stripArea2 x0 x1 y0 y1 s0 s1 : ℝ) / 2 + 2 * ((x1 - x0 : ℕ) : ℝ) := by
    have hfc : Continuous f :=
      (((continuous_const.sub continuous_id).min continuous_const).sub
        ((continuous_const.sub continuous_id).max continuous_const)).max continuous_const
    have hunit : ∀ x : ℕ, slice x ≤ (∫ u in ((x : ℝ) - 1)..(x : ℝ), f u) + 2 := by
      intro x
      have hpt : ∀ u ∈ Set.Icc ((x : ℝ) - 1) (x : ℝ), f x - 2 ≤ f u := by
        intro u hu
        have habs : |(x : ℝ) - u| ≤ 1 := by
          rw [abs_le]; constructor <;> linarith [hu.1, hu.2]
        have := hlip (x : ℝ) u
        linarith
      have h1 : ∫ u in ((x : ℝ) - 1)..(x : ℝ), (f x - 2) ≤ ∫ u in ((x : ℝ) - 1)..(x : ℝ), f u :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hfc.intervalIntegrable _ _) hpt
      have h2 : ∫ _ in ((x : ℝ) - 1)..(x : ℝ), (f x - 2) = f x - 2 := by
        simp [intervalIntegral.integral_const]
      rw [h2] at h1
      have hfx : slice x = f (x : ℝ) := rfl
      linarith
    have hsum_int : ∑ x ∈ Finset.Ioc x0 x1, (∫ u in ((x : ℝ) - 1)..(x : ℝ), f u) =
        ∫ u in (x0 : ℝ)..(x1 : ℝ), f u := by
      induction x1, hx using Nat.le_induction with
      | base => simp
      | succ k hxk ih =>
        rw [Finset.sum_Ioc_succ_top (by omega), ih]
        have hk : (((k + 1 : ℕ) : ℝ) - 1) = (k : ℝ) := by push_cast; ring
        rw [hk, intervalIntegral.integral_add_adjacent_intervals
          (hfc.intervalIntegrable _ _) (hfc.intervalIntegrable _ _)]
    calc ∑ x ∈ Finset.Ioc x0 x1, slice x
        ≤ ∑ x ∈ Finset.Ioc x0 x1, ((∫ u in ((x : ℝ) - 1)..(x : ℝ), f u) + 2) :=
          Finset.sum_le_sum fun x _ => hunit x
      _ = (∫ u in (x0 : ℝ)..(x1 : ℝ), f u) + 2 * ((x1 - x0 : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib, hsum_int, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]; ring
      _ = (stripArea2 x0 x1 y0 y1 s0 s1 : ℝ) / 2 + 2 * ((x1 - x0 : ℕ) : ℝ) := by
          have hr := stripArea2_real_eq (x0 : ℤ) (x1 : ℤ) (y0 : ℤ) (y1 : ℤ) (s0 : ℤ) (s1 : ℤ)
            (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hs)
          simpa [f] using congrArg (· + 2 * ((x1 - x0 : ℕ) : ℝ)) hr
  -- Wait: hrow gives slice x / 2 + 1, so summing gives (stripArea2/2 + 2*(x1-x0))/2 + (x1-x0) = stripArea2/4 + 2*(x1-x0)!
  have hcard_eq : (Finset.Ioc x0 x1 ×ˢ Finset.Ioc y0 y1).filter
      (fun p : ℕ × ℕ => s0 < p.1 + p.2 ∧ p.1 + p.2 ≤ s1 ∧ (p.1 + p.2) % 2 = 0) =
      (Finset.Ioc x0 x1).biUnion (fun x =>
        ((Finset.Ioc y0 y1).filter (fun y : ℕ => s0 < x + y ∧ x + y ≤ s1 ∧ (x + y) % 2 = 0)).image
          (fun y => (x, y))) := by
    ext ⟨x, y⟩; simp [Finset.mem_biUnion, Finset.mem_image, Finset.mem_product]
    tauto
  have hcard_sum : ((Finset.Ioc x0 x1 ×ˢ Finset.Ioc y0 y1).filter
      (fun p : ℕ × ℕ => s0 < p.1 + p.2 ∧ p.1 + p.2 ≤ s1 ∧ (p.1 + p.2) % 2 = 0)).card ≤
      ∑ x ∈ Finset.Ioc x0 x1,
        ((Finset.Ioc y0 y1).filter (fun y : ℕ => s0 < x + y ∧ x + y ≤ s1 ∧ (x + y) % 2 = 0)).card := by
    rw [hcard_eq]
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun x _ => Finset.card_image_le)
  have hcard_R : (((Finset.Ioc x0 x1 ×ˢ Finset.Ioc y0 y1).filter
      (fun p : ℕ × ℕ => s0 < p.1 + p.2 ∧ p.1 + p.2 ≤ s1 ∧ (p.1 + p.2) % 2 = 0)).card : ℝ) ≤
      ∑ x ∈ Finset.Ioc x0 x1, (slice x / 2 + 1) := by
    calc _ ≤ ∑ x ∈ Finset.Ioc x0 x1,
            (((Finset.Ioc y0 y1).filter (fun y : ℕ => s0 < x + y ∧ x + y ≤ s1 ∧ (x + y) % 2 = 0)).card : ℝ) := by
            exact_mod_cast hcard_sum
      _ ≤ ∑ x ∈ Finset.Ioc x0 x1, (slice x / 2 + 1) := Finset.sum_le_sum fun x _ => hrow x
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one] at hcard_R
  have hsub_cast : ((x1 - x0 : ℕ) : ℝ) = (x1 : ℝ) - (x0 : ℝ) := Nat.cast_sub hx
  linarith

/-- Continuity/Lipschitz bound on `stripArea2` when endpoints are perturbed by at most `1`. -/
lemma stripArea2_bn_le (n s1 s2 s3 : ℕ) (hs1 : s1 < 12) (hs2 : s2 < 12) (hs3 : s3 < 12) :
    (stripArea2 (bn n s1) (bn n (s1 + 1)) (bn n s3) (bn n (s3 + 1))
      (2 * bn n s2) (2 * bn n (s2 + 1)) : ℝ) ≤
      (stripArea2 (bp s1) (bp (s1 + 1)) (bp s3) (bp (s3 + 1))
        (2 * bp s2) (2 * bp (s2 + 1)) : ℝ) * ((n : ℝ) / W) ^ 2 + 128 * n + 128 := by
  set α : ℝ := (n : ℝ) / W
  have hW : (0 : ℝ) < W := by norm_num [W]
  have hα_nn : 0 ≤ α := by positivity
  have hbn_le : ∀ s, (bn n s : ℝ) ≤ bp s * α := by
    intro s
    have h1 : (bn n s : ℝ) * W ≤ (bp s * n : ℕ) := by
      exact_mod_cast Nat.div_mul_le_self (bp s * n) W
    push_cast at h1
    dsimp only [α]; rw [mul_div_assoc']; exact (le_div_iff₀ hW).mpr h1
  have hbn_ge : ∀ s, bp s * α - 1 ≤ (bn n s : ℝ) := by
    intro s
    have h1 : (bp s * n : ℕ) < (bn n s + 1) * W := by
      have hdiv := Nat.div_add_mod (bp s * n) W
      have hmod := Nat.mod_lt (bp s * n) (show 0 < W by norm_num [W])
      dsimp only [bn]
      nlinarith
    have h1R : (bp s : ℝ) * n < ((bn n s : ℝ) + 1) * W := by exact_mod_cast h1
    dsimp only [α]
    have : (bp s : ℝ) * ((n : ℝ) / W) < (bn n s : ℝ) + 1 := by
      rw [mul_div_assoc']; exact (div_lt_iff₀ hW).mpr h1R
    linarith
  have hbp_le : ∀ s, (bp s : ℝ) ≤ 548 := fun s => by
    exact_mod_cast (show bp s ≤ 548 by unfold bp; split <;> omega)
  have hbp_α_le : ∀ s, (bp s : ℝ) * α ≤ n := by
    intro s
    have : (bp s : ℝ) * α ≤ 548 * α := mul_le_mul_of_nonneg_right (hbp_le s) hα_nn
    have hW548 : (548 : ℝ) * α = (n : ℝ) := by dsimp only [α, W]; push_cast; field_simp
    linarith
  have hbp_α_nn : ∀ s, 0 ≤ (bp s : ℝ) * α := fun s => mul_nonneg (Nat.cast_nonneg _) hα_nn
  have hbn_abs : ∀ s, |((bn n s : ℝ)) - (bp s : ℝ) * α| ≤ 1 := by
    intro s; rw [abs_le]; constructor <;> linarith [hbn_ge s, hbn_le s]
  have hbn_le_n : ∀ s, (bn n s : ℝ) ≤ n := fun s => (hbn_le s).trans (hbp_α_le s)
  have hbn_nn : ∀ s, 0 ≤ (bn n s : ℝ) := fun s => Nat.cast_nonneg _
  have hterm : ∀ (a b : ℝ), |a - b| ≤ 4 → |a| ≤ 2 * (n : ℝ) + 2 → |b| ≤ 2 * (n : ℝ) + 2 →
      |(max a 0) ^ 2 - (max b 0) ^ 2| ≤ 16 * (n : ℝ) + 16 := by
    intro a b hab ha hb
    have hdiff : |max a 0 - max b 0| ≤ |a - b| := abs_max_sub_max_le_abs a b 0
    have hsum : max a 0 + max b 0 ≤ 4 * (n : ℝ) + 4 := by
      have : max a 0 ≤ 2 * (n : ℝ) + 2 := max_le (by linarith [(abs_le.mp ha).2]) (by positivity)
      have : max b 0 ≤ 2 * (n : ℝ) + 2 := max_le (by linarith [(abs_le.mp hb).2]) (by positivity)
      linarith
    have hnn : 0 ≤ max a 0 + max b 0 := add_nonneg (le_max_right _ _) (le_max_right _ _)
    calc |(max a 0) ^ 2 - (max b 0) ^ 2|
        = |max a 0 - max b 0| * |max a 0 + max b 0| := by rw [← abs_mul]; ring_nf
      _ = |max a 0 - max b 0| * (max a 0 + max b 0) := by rw [abs_of_nonneg hnn]
      _ ≤ 4 * (4 * (n : ℝ) + 4) := mul_le_mul (hdiff.trans hab) hsum hnn (by norm_num)
      _ = 16 * (n : ℝ) + 16 := by ring
  -- Wait: 8 * (16n + 16) = 128n + 128; let's use exact 128n + 128 or keep |a-b| ≤ 4 cleanly!
  have hpair : ∀ (i j k : ℕ),
      |(max (2 * (bn n j : ℝ) - (bn n i : ℝ) - (bn n k : ℝ)) 0) ^ 2 -
       (max (2 * ((bp j : ℝ) * α) - (bp i : ℝ) * α - (bp k : ℝ) * α) 0) ^ 2| ≤
        16 * (n : ℝ) + 16 := by
    intro i j k
    have hi := abs_le.mp (hbn_abs i)
    have hj := abs_le.mp (hbn_abs j)
    have hk := abs_le.mp (hbn_abs k)
    have hab : |(2 * (bn n j : ℝ) - (bn n i : ℝ) - (bn n k : ℝ)) -
        (2 * ((bp j : ℝ) * α) - (bp i : ℝ) * α - (bp k : ℝ) * α)| ≤ 4 := by
      rw [abs_le]; constructor <;> linarith
    have ha : |2 * (bn n j : ℝ) - (bn n i : ℝ) - (bn n k : ℝ)| ≤ 2 * (n : ℝ) + 2 := by
      rw [abs_le]; constructor <;> linarith [hbn_nn i, hbn_nn j, hbn_nn k, hbn_le_n i, hbn_le_n j, hbn_le_n k]
    have hb : |2 * ((bp j : ℝ) * α) - (bp i : ℝ) * α - (bp k : ℝ) * α| ≤ 2 * (n : ℝ) + 2 := by
      rw [abs_le]; constructor <;> linarith [hbp_α_nn i, hbp_α_nn j, hbp_α_nn k, hbp_α_le i, hbp_α_le j, hbp_α_le k]
    exact hterm _ _ hab ha hb
  have hmax_sq : ∀ z : ℝ, (max (z * α) 0) ^ 2 = (max z 0) ^ 2 * α ^ 2 := by
    intro z
    by_cases hz : 0 ≤ z
    · rw [max_eq_left hz, max_eq_left (mul_nonneg hz hα_nn)]; ring
    · rw [max_eq_right (le_of_not_ge hz), max_eq_right (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hz) hα_nn)]; ring
  simp only [stripArea2, Int.cast_sub, rectTri2_cast]
  push_cast
  have h1 := (abs_le.mp (hpair s1 (s2 + 1) s3)).2
  have h2 := (abs_le.mp (hpair (s1 + 1) (s2 + 1) s3)).1
  have h3 := (abs_le.mp (hpair s1 (s2 + 1) (s3 + 1))).1
  have h4 := (abs_le.mp (hpair (s1 + 1) (s2 + 1) (s3 + 1))).2
  have h5 := (abs_le.mp (hpair s1 s2 s3)).1
  have h6 := (abs_le.mp (hpair (s1 + 1) s2 s3)).2
  have h7 := (abs_le.mp (hpair s1 s2 (s3 + 1))).2
  have h8 := (abs_le.mp (hpair (s1 + 1) s2 (s3 + 1))).1
  simp_rw [show ∀ a b c : ℝ, 2 * (a * α) - b * α - c * α = (2 * a - b - c) * α by intros; ring, hmax_sq] at h1 h2 h3 h4 h5 h6 h7 h8
  linarith


private lemma foldl_add_range_int (f : ℕ → ℤ) (m : ℕ) :
    (List.range m).foldl (fun acc k => acc + f k) 0 = ∑ k ∈ Finset.range m, f k := by
  have h1 : ∀ (l : List ℕ) (acc : ℤ),
      l.foldl (fun a k => a + f k) acc = acc + (l.map f).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih => intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  rw [h1, zero_add]
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ,
      List.map_singleton, List.sum_singleton]

lemma sum_totalMonoArea2 :
    ∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
      (if s1 ≤ s3 ∧ segCol s1 = segCol s3 then
        ∑ s2 ∈ Finset.range 12,
          (if segCol s2 = segCol s1 then
            (if s1 = s3 then (1 : ℤ) else 2) *
              stripArea2 (bp s1) (bp (s1 + 1)) (bp s3) (bp (s3 + 1))
                (2 * bp s2) (2 * bp (s2 + 1))
          else 0)
      else 0) = 128232 := by
  decide +kernel

/-- Finite-`n` upper bound on the monochromatic 3-AP count of the PRS08 coloring `cUB n`. -/
theorem monoCount_cUB_le (n : ℕ) :
    (((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ =>
      p.1 + 2 * p.2 ≤ n ∧ cUB n (p.1 + p.2) = cUB n p.1 ∧ cUB n (p.1 + 2 * p.2) = cUB n p.1).card : ℝ) ≤
      (117 / 2192 : ℝ) * (n : ℝ) ^ 2 + 100000 * (n : ℝ) + 100000 := by
  let P : Finset (ℕ × ℕ) := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p =>
    p.1 + 2 * p.2 ≤ n ∧ cUB n (p.1 + p.2) = cUB n p.1 ∧ cUB n (p.1 + 2 * p.2) = cUB n p.1
  let box (s1 s2 s3 : ℕ) : Finset (ℕ × ℕ) :=
    (Finset.Ioc (bn n s1) (bn n (s1 + 1)) ×ˢ Finset.Ioc (bn n s3) (bn n (s3 + 1))).filter
      (fun q => 2 * bn n s2 < q.1 + q.2 ∧ q.1 + q.2 ≤ 2 * bn n (s2 + 1) ∧ (q.1 + q.2) % 2 = 0)
  let Q : Finset (ℕ × ℕ) := P.image (fun p => (p.1, p.1 + 2 * p.2))
  have hQ_card : P.card = Q.card := (Finset.card_image_of_injOn (by
    intro ⟨a1, d1⟩ _ ⟨a2, d2⟩ _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (by omega))).symm
  let Qdiag : Finset (ℕ × ℕ) := Q.filter fun q => segOf n q.1 = segOf n q.2
  let Qoff : Finset (ℕ × ℕ) := Q.filter fun q => segOf n q.1 < segOf n q.2
  have hdisj : Disjoint Qdiag Qoff := by
    rw [Finset.disjoint_left]; intro q h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hunion : Qdiag ∪ Qoff = Q := by
    ext q; simp only [Finset.mem_union, Finset.mem_filter, Qdiag, Qoff]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hq
      obtain ⟨⟨a, d⟩, hp, rfl⟩ := Finset.mem_image.mp hq
      have hp' := Finset.mem_filter.mp hp
      have ha := Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).1
      have hd := Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).2
      have hbd := hp'.2.1
      by_cases heq : segOf n a = segOf n (a + 2 * d)
      · exact Or.inl ⟨hq, heq⟩
      · refine Or.inr ⟨hq, ?_⟩
        dsimp only
        by_contra hge
        have hlt : segOf n (a + 2 * d) < segOf n a := by omega
        have h1 := (mem_Ioc_segOf n a ha.1 (by omega)).1
        have h2 := (mem_Ioc_segOf n (a + 2 * d) (by omega) hbd).2
        have hm := bn_mono n (show segOf n (a + 2 * d) + 1 ≤ segOf n a by omega)
        omega
  have hcard_split : Q.card = Qdiag.card + Qoff.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have hdiag_le : 2 * Qdiag.card ≤
      ∑ s1 ∈ Finset.range 12, ∑ s2 ∈ Finset.range 12,
        (if segCol s2 = segCol s1 then (box s1 s2 s1).card else 0) := by
    have hdisj_sw : Disjoint Qdiag (Qdiag.image Prod.swap) := by
      rw [Finset.disjoint_left]; intro q h1 h2
      obtain ⟨⟨a1, d1⟩, hp1, hq1⟩ := Finset.mem_image.mp (Finset.mem_filter.mp h1).1
      obtain ⟨q', hq', rfl⟩ := Finset.mem_image.mp h2
      obtain ⟨⟨a2, d2⟩, hp2, hq2⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq').1
      have hd1 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp1).1).2).1
      have hd2 := (Finset.mem_Icc.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp2).1).2).1
      subst hq2; simp only [Prod.swap, Prod.mk.injEq] at hq1; omega
    have hmem_box : ∀ p ∈ Qdiag, ∃ s1 s2 : ℕ, s1 < 12 ∧ s2 < 12 ∧ segCol s2 = segCol s1 ∧ p ∈ box s1 s2 s1 := by
      intro p hp
      obtain ⟨⟨a, d⟩, hP, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hp).1
      have hP' := Finset.mem_filter.mp hP
      have ha := Finset.mem_Icc.mp (Finset.mem_product.mp hP'.1).1
      have hd := Finset.mem_Icc.mp (Finset.mem_product.mp hP'.1).2
      have hbd := hP'.2.1
      have hcol := hP'.2.2
      have hs_eq : segOf n a = segOf n (a + 2 * d) := (Finset.mem_filter.mp hp).2
      refine ⟨segOf n a, segOf n (a + d), segOf_lt n a, segOf_lt n (a + d),
        hcol.1, ?_⟩
      have h1 := mem_Ioc_segOf n a ha.1 (by omega)
      have h2 := mem_Ioc_segOf n (a + d) (by omega) (by omega)
      have h3 := mem_Ioc_segOf n (a + 2 * d) (by omega) hbd
      rw [← hs_eq] at h3
      simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc]
      exact ⟨⟨h1, h3⟩, by omega, by omega, by omega⟩
    have hsub : Qdiag ∪ Qdiag.image Prod.swap ⊆
        (Finset.range 12).biUnion fun s1 =>
          (Finset.range 12).biUnion fun s2 =>
            if segCol s2 = segCol s1 then box s1 s2 s1 else ∅ := by
      intro q hq
      rcases Finset.mem_union.mp hq with h1 | h2
      · obtain ⟨s1, s2, hs1, hs2, hcs, hb⟩ := hmem_box q h1
        exact Finset.mem_biUnion.mpr ⟨s1, Finset.mem_range.mpr hs1,
          Finset.mem_biUnion.mpr ⟨s2, Finset.mem_range.mpr hs2, by simp [hcs, hb]⟩⟩
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h2
        obtain ⟨s1, s2, hs1, hs2, hcs, hb⟩ := hmem_box p hp
        refine Finset.mem_biUnion.mpr ⟨s1, Finset.mem_range.mpr hs1,
          Finset.mem_biUnion.mpr ⟨s2, Finset.mem_range.mpr hs2, ?_⟩⟩
        simp only [hcs, ↓reduceIte, box, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc, Prod.swap] at hb ⊢
        exact ⟨⟨hb.1.2, hb.1.1⟩, by omega, by omega, by omega⟩
    calc 2 * Qdiag.card
        = Qdiag.card + (Qdiag.image Prod.swap).card := by
          rw [Finset.card_image_of_injective _ Prod.swap_injective]; omega
      _ = (Qdiag ∪ Qdiag.image Prod.swap).card := (Finset.card_union_of_disjoint hdisj_sw).symm
      _ ≤ _ := Finset.card_le_card hsub
      _ ≤ ∑ s1 ∈ Finset.range 12, ∑ s2 ∈ Finset.range 12,
            (if segCol s2 = segCol s1 then (box s1 s2 s1).card else 0) := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s1 _ => ?_)
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s2 _ => ?_)
          split_ifs <;> simp
  have hoff_le : Qoff.card ≤
      ∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
        (if s1 < s3 ∧ segCol s1 = segCol s3 then
          ∑ s2 ∈ Finset.range 12, (if segCol s2 = segCol s1 then (box s1 s2 s3).card else 0)
        else 0) := by
    have hsub : Qoff ⊆ (Finset.range 12).biUnion fun s1 =>
        (Finset.range 12).biUnion fun s3 =>
          if s1 < s3 ∧ segCol s1 = segCol s3 then
            (Finset.range 12).biUnion fun s2 =>
              if segCol s2 = segCol s1 then box s1 s2 s3 else ∅
          else ∅ := by
      intro q hq
      have hqQ := (Finset.mem_filter.mp hq).1
      have hlt := (Finset.mem_filter.mp hq).2
      obtain ⟨⟨a, d⟩, hP, rfl⟩ := Finset.mem_image.mp hqQ
      have hP' := Finset.mem_filter.mp hP
      have ha := Finset.mem_Icc.mp (Finset.mem_product.mp hP'.1).1
      have hd := Finset.mem_Icc.mp (Finset.mem_product.mp hP'.1).2
      have hbd := hP'.2.1
      have hcol := hP'.2.2
      let s1 := segOf n a
      let s2 := segOf n (a + d)
      let s3 := segOf n (a + 2 * d)
      refine Finset.mem_biUnion.mpr ⟨s1, Finset.mem_range.mpr (segOf_lt n a),
        Finset.mem_biUnion.mpr ⟨s3, Finset.mem_range.mpr (segOf_lt n (a + 2 * d)), ?_⟩⟩
      have hc13 : segCol s1 = segCol s3 := hcol.2.symm
      have hc12 : segCol s2 = segCol s1 := hcol.1
      have h1 := mem_Ioc_segOf n a ha.1 (by omega)
      have h2 := mem_Ioc_segOf n (a + d) (by omega) (by omega)
      have h3 := mem_Ioc_segOf n (a + 2 * d) (by omega) hbd
      rw [ite_eq_left (show s1 < s3 ∧ segCol s1 = segCol s3 from ⟨hlt, hc13⟩)]
      exact Finset.mem_biUnion.mpr ⟨s2, Finset.mem_range.mpr (segOf_lt n (a + d)), by
        rw [ite_eq_left hc12]
        simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc]
        exact ⟨⟨h1, h3⟩, by linarith [h2.1], by linarith [h2.2], by omega⟩⟩
    calc Qoff.card
        ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := by
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s1 _ => ?_)
          refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s3 _ => ?_)
          split_ifs
          · refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun s2 _ => ?_)
            split_ifs <;> simp
          · simp
  have hnat_comb : 2 * Q.card ≤
      ∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
        (if s1 ≤ s3 ∧ segCol s1 = segCol s3 then
          ∑ s2 ∈ Finset.range 12,
            (if segCol s2 = segCol s1 then
              (if s1 = s3 then 1 else 2) * (box s1 s2 s3).card
            else 0)
        else 0) := by
    have hdiag_rw : (∑ s1 ∈ Finset.range 12, ∑ s2 ∈ Finset.range 12,
          (if segCol s2 = segCol s1 then (box s1 s2 s1).card else 0)) =
        ∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
          (if s1 = s3 then
            ∑ s2 ∈ Finset.range 12, (if segCol s2 = segCol s1 then (box s1 s2 s3).card else 0)
          else 0) := by
      refine Finset.sum_congr rfl fun s1 hs1 => ?_
      symm
      rw [Finset.sum_eq_single s1]
      · simp
      · intro s3 _ hne; exact ite_eq_right hne.symm
      · intro h; exact absurd hs1 h
    have hsum_eq :
        (∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
          (if s1 = s3 then
            ∑ s2 ∈ Finset.range 12, (if segCol s2 = segCol s1 then (box s1 s2 s3).card else 0)
          else 0)) +
        2 * (∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
          (if s1 < s3 ∧ segCol s1 = segCol s3 then
            ∑ s2 ∈ Finset.range 12, (if segCol s2 = segCol s1 then (box s1 s2 s3).card else 0)
          else 0)) =
        ∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
          (if s1 ≤ s3 ∧ segCol s1 = segCol s3 then
            ∑ s2 ∈ Finset.range 12,
              (if segCol s2 = segCol s1 then
                (if s1 = s3 then 1 else 2) * (box s1 s2 s3).card
              else 0)
          else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s1 _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s3 _ => ?_
      by_cases heq : s1 = s3
      · subst heq; simp
      · by_cases hlt : s1 < s3
        · have hle : s1 ≤ s3 := le_of_lt hlt
          by_cases hc : segCol s1 = segCol s3
          · simp only [heq, ↓reduceIte, zero_add, hlt, hle, hc, and_self, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s2 _ => ?_
            by_cases hc2 : segCol s2 = segCol s1 <;> simp [hc2]
          · simp [heq, hlt, hle, hc]
        · have hle : ¬(s1 ≤ s3) := by omega
          simp [heq, hlt, hle]
    omega
  have h2Q_le : 2 * (Q.card : ℝ) ≤
      ∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
        (if s1 ≤ s3 ∧ segCol s1 = segCol s3 then
          ∑ s2 ∈ Finset.range 12,
            (if segCol s2 = segCol s1 then
              (if s1 = s3 then (1 : ℝ) else 2) * ((box s1 s2 s3).card : ℝ)
            else 0)
        else 0) := by
    have hcast : ((2 * Q.card : ℕ) : ℝ) ≤
        ((∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
          (if s1 ≤ s3 ∧ segCol s1 = segCol s3 then
            ∑ s2 ∈ Finset.range 12,
              (if segCol s2 = segCol s1 then
                (if s1 = s3 then 1 else 2) * (box s1 s2 s3).card
              else 0)
          else 0) : ℕ) : ℝ) := Nat.cast_le.mpr hnat_comb
    rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
    refine hcast.trans_eq ?_
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun s1 _ => ?_
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun s3 _ => ?_
    by_cases hcond : s1 ≤ s3 ∧ segCol s1 = segCol s3
    · rw [ite_eq_left hcond, ite_eq_left hcond, Nat.cast_sum]
      refine Finset.sum_congr rfl fun s2 _ => ?_
      by_cases hc2 : segCol s2 = segCol s1
      · rw [ite_eq_left hc2, ite_eq_left hc2, Nat.cast_mul]
        by_cases h13 : s1 = s3 <;> simp [h13]
      · simp [hc2]
    · simp [hcond]
  have hbox_bound : ∀ s1 s2 s3 : ℕ, s1 < 12 → s2 < 12 → s3 < 12 →
      ((box s1 s2 s3).card : ℝ) ≤
        (stripArea2 (bp s1) (bp (s1 + 1)) (bp s3) (bp (s3 + 1))
          (2 * bp s2) (2 * bp (s2 + 1)) : ℝ) / 4 * ((n : ℝ) / W) ^ 2 + 34 * (n : ℝ) + 34 := by
    intro s1 s2 s3 hs1 hs2 hs3
    have h1 := card_even_strip_le (bn n s1) (bn n (s1 + 1)) (bn n s3) (bn n (s3 + 1))
      (2 * bn n s2) (2 * bn n (s2 + 1))
      (bn_mono n (Nat.le_succ s1)) (bn_mono n (Nat.le_succ s3))
      (Nat.mul_le_mul_left 2 (bn_mono n (Nat.le_succ s2)))
    have h2 := stripArea2_bn_le n s1 s2 s3 hs1 hs2 hs3
    have hbn_le_n : (bn n (s1 + 1) : ℝ) ≤ n := by
      exact_mod_cast (bn_mono n (show s1 + 1 ≤ 12 by omega)).trans_eq (bn_twelve n)
    have hbn_nn : (0 : ℝ) ≤ bn n s1 := Nat.cast_nonneg _
    dsimp only [box]
    push_cast at h1 ⊢
    linarith
  have hmain :
      ∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
        (if s1 ≤ s3 ∧ segCol s1 = segCol s3 then
          ∑ s2 ∈ Finset.range 12,
            (if segCol s2 = segCol s1 then
              (if s1 = s3 then (1 : ℝ) else 2) *
                ((stripArea2 (bp s1) (bp (s1 + 1)) (bp s3) (bp (s3 + 1))
                  (2 * bp s2) (2 * bp (s2 + 1)) : ℝ) / 4 * ((n : ℝ) / W) ^ 2)
            else 0)
        else 0) =
      (128232 : ℝ) / 4 * ((n : ℝ) / W) ^ 2 := by
    have hcast := congrArg (fun z : ℤ => (z : ℝ) / 4 * ((n : ℝ) / W) ^ 2) sum_totalMonoArea2
    rw [show (128232 : ℝ) / 4 * ((n : ℝ) / W) ^ 2 = ((128232 : ℤ) : ℝ) / 4 * ((n : ℝ) / W) ^ 2 by norm_num]
    rw [← hcast]
    simp only [Int.cast_sum, apply_ite (Int.cast (R := ℝ)), Int.cast_mul, Int.cast_one,
      Int.cast_ofNat, Int.cast_zero, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s1 _ => Finset.sum_congr rfl fun s3 _ => ?_
    by_cases hcond : s1 ≤ s3 ∧ segCol s1 = segCol s3
    · rw [ite_eq_left hcond, ite_eq_left hcond, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s2 _ => ?_
      by_cases hc2 : segCol s2 = segCol s1
      · rw [ite_eq_left hc2, ite_eq_left hc2]
        by_cases h13 : s1 = s3 <;> simp only [h13, ↓reduceIte] <;> ring
      · rw [ite_eq_right hc2, ite_eq_right hc2]; ring
    · simp [hcond]
  have herr :
      ∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
        (if s1 ≤ s3 ∧ segCol s1 = segCol s3 then
          ∑ s2 ∈ Finset.range 12,
            (if segCol s2 = segCol s1 then
              (if s1 = s3 then (1 : ℝ) else 2) * (34 * (n : ℝ) + 34)
            else 0)
        else 0) ≤
      2 * 12 * 12 * 12 * (34 * (n : ℝ) + 34) := by
    calc _ ≤ ∑ _s1 ∈ Finset.range 12, ∑ _s3 ∈ Finset.range 12, ∑ _s2 ∈ Finset.range 12,
            (2 * (34 * (n : ℝ) + 34)) := by
          refine Finset.sum_le_sum fun s1 _ => Finset.sum_le_sum fun s3 _ => ?_
          by_cases hcond : s1 ≤ s3 ∧ segCol s1 = segCol s3
          · rw [ite_eq_left hcond]
            refine Finset.sum_le_sum fun s2 _ => ?_
            have hnn : 0 ≤ 34 * (n : ℝ) + 34 := by positivity
            by_cases hc2 : segCol s2 = segCol s1
            · rw [ite_eq_left hc2]
              by_cases h13 : s1 = s3 <;> simp only [h13, ↓reduceIte] <;> linarith
            · rw [ite_eq_right hc2]; linarith
          · rw [ite_eq_right hcond]
            exact Finset.sum_nonneg fun _ _ => by positivity
      _ = 2 * 12 * 12 * 12 * (34 * (n : ℝ) + 34) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hstep :
      ∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
        (if s1 ≤ s3 ∧ segCol s1 = segCol s3 then
          ∑ s2 ∈ Finset.range 12,
            (if segCol s2 = segCol s1 then
              (if s1 = s3 then (1 : ℝ) else 2) * ((box s1 s2 s3).card : ℝ)
            else 0)
        else 0) ≤
      (128232 : ℝ) / 4 * ((n : ℝ) / W) ^ 2 + 2 * 12 * 12 * 12 * (34 * (n : ℝ) + 34) := by
    rw [← hmain]
    have hsum_le :
        (∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
          (if s1 ≤ s3 ∧ segCol s1 = segCol s3 then
            ∑ s2 ∈ Finset.range 12,
              (if segCol s2 = segCol s1 then
                (if s1 = s3 then (1 : ℝ) else 2) * ((box s1 s2 s3).card : ℝ)
              else 0)
          else 0)) ≤
        ∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
          ((if s1 ≤ s3 ∧ segCol s1 = segCol s3 then
            ∑ s2 ∈ Finset.range 12,
              (if segCol s2 = segCol s1 then
                (if s1 = s3 then (1 : ℝ) else 2) *
                  ((stripArea2 (bp s1) (bp (s1 + 1)) (bp s3) (bp (s3 + 1))
                    (2 * bp s2) (2 * bp (s2 + 1)) : ℝ) / 4 * ((n : ℝ) / W) ^ 2)
              else 0)
          else 0) +
          (if s1 ≤ s3 ∧ segCol s1 = segCol s3 then
            ∑ s2 ∈ Finset.range 12,
              (if segCol s2 = segCol s1 then
                (if s1 = s3 then (1 : ℝ) else 2) * (34 * (n : ℝ) + 34)
              else 0)
          else 0)) := by
      refine Finset.sum_le_sum fun s1 hs1 => Finset.sum_le_sum fun s3 hs3 => ?_
      by_cases hcond : s1 ≤ s3 ∧ segCol s1 = segCol s3
      · rw [ite_eq_left hcond, ite_eq_left hcond, ite_eq_left hcond, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun s2 hs2 => ?_
        by_cases hc2 : segCol s2 = segCol s1
        · rw [ite_eq_left hc2, ite_eq_left hc2, ite_eq_left hc2]
          have hb := hbox_bound s1 s2 s3 (Finset.mem_range.mp hs1) (Finset.mem_range.mp hs2)
            (Finset.mem_range.mp hs3)
          have hw_nn : (0 : ℝ) ≤ if s1 = s3 then 1 else 2 := by by_cases h13 : s1 = s3 <;> simp [h13]
          calc (if s1 = s3 then (1 : ℝ) else 2) * ((box s1 s2 s3).card : ℝ)
              ≤ (if s1 = s3 then (1 : ℝ) else 2) *
                  ((stripArea2 (bp s1) (bp (s1 + 1)) (bp s3) (bp (s3 + 1))
                    (2 * bp s2) (2 * bp (s2 + 1)) : ℝ) / 4 * ((n : ℝ) / W) ^ 2 + (34 * (n : ℝ) + 34)) :=
                mul_le_mul_of_nonneg_left (by linarith) hw_nn
            _ = _ := by ring
        · rw [ite_eq_right hc2, ite_eq_right hc2, ite_eq_right hc2]; norm_num
      · rw [ite_eq_right hcond, ite_eq_right hcond, ite_eq_right hcond]; norm_num
    have hsplit : ∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
          ((if s1 ≤ s3 ∧ segCol s1 = segCol s3 then
            ∑ s2 ∈ Finset.range 12,
              (if segCol s2 = segCol s1 then
                (if s1 = s3 then (1 : ℝ) else 2) *
                  ((stripArea2 (bp s1) (bp (s1 + 1)) (bp s3) (bp (s3 + 1))
                    (2 * bp s2) (2 * bp (s2 + 1)) : ℝ) / 4 * ((n : ℝ) / W) ^ 2)
              else 0)
          else 0) +
          (if s1 ≤ s3 ∧ segCol s1 = segCol s3 then
            ∑ s2 ∈ Finset.range 12,
              (if segCol s2 = segCol s1 then
                (if s1 = s3 then (1 : ℝ) else 2) * (34 * (n : ℝ) + 34)
              else 0)
          else 0)) =
        (∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
          (if s1 ≤ s3 ∧ segCol s1 = segCol s3 then
            ∑ s2 ∈ Finset.range 12,
              (if segCol s2 = segCol s1 then
                (if s1 = s3 then (1 : ℝ) else 2) *
                  ((stripArea2 (bp s1) (bp (s1 + 1)) (bp s3) (bp (s3 + 1))
                    (2 * bp s2) (2 * bp (s2 + 1)) : ℝ) / 4 * ((n : ℝ) / W) ^ 2)
              else 0)
          else 0)) +
        (∑ s1 ∈ Finset.range 12, ∑ s3 ∈ Finset.range 12,
          (if s1 ≤ s3 ∧ segCol s1 = segCol s3 then
            ∑ s2 ∈ Finset.range 12,
              (if segCol s2 = segCol s1 then
                (if s1 = s3 then (1 : ℝ) else 2) * (34 * (n : ℝ) + 34)
              else 0)
          else 0)) := by
      simp_rw [Finset.sum_add_distrib]
    linarith
  have hQ_eq : (P.card : ℝ) = (Q.card : ℝ) := by exact_mod_cast hQ_card
  have hconst : (128232 : ℝ) / 4 * ((n : ℝ) / W) ^ 2 = 2 * ((117 / 2192 : ℝ) * (n : ℝ) ^ 2) := by
    dsimp only [W]; push_cast; ring
  have hlin_le : 2 * 12 * 12 * 12 * (34 * (n : ℝ) + 34) ≤ 2 * (100000 * (n : ℝ) + 100000) := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  linarith

end Erdos1186UB
