module

public import Mathlib
public import Solution.PSD

@[expose] public section

open scoped BigOperators
open Erdos1186Cert

namespace Erdos1186LB

/-- Spin representation `±1` of a 2-coloring. -/
def spin (c : ℕ → Bool) (k : ℕ) : ℝ := if c k then 1 else -1

lemma spin_sq (c : ℕ → Bool) (k : ℕ) : spin c k ^ 2 = 1 := by
  unfold spin; cases c k <;> norm_num

lemma abs_spin (c : ℕ → Bool) (k : ℕ) : |spin c k| = 1 := by
  unfold spin; cases c k <;> norm_num

/-- Indicator of `j + 1 ≤ 2i ≤ j + n` (i.e. `2i - j ∈ {1, ..., n}`). -/
def bInd (n i j : ℕ) : ℝ := if j + 1 ≤ 2 * i ∧ 2 * i ≤ j + n then 1 else 0

/-- Exact 4× indicator identity for monochromatic 3-term APs. -/
lemma four_mono_eq (c : ℕ → Bool) (x m z : ℕ) :
    (if c m = c x ∧ c z = c x then (4 : ℝ) else 0) =
      1 + spin c x * spin c z + spin c x * spin c m + spin c m * spin c z := by
  unfold spin
  cases c x <;> cases c m <;> cases c z <;> norm_num

/-- Exact mismatch count between `bInd (128 * q) i j` and `bVal (u + 1) (v + 1)`
over all `(i, j) ∈ {1, ..., 128*q}^2` for any even `q`:
the total number of mismatched entries is at most `64 * q^2`! -/
lemma total_b_mismatch_le (q : ℕ) (hq : q % 2 = 0) :
    ∑ u : Fin 128, ∑ v : Fin 128,
      ((Finset.Ioc (u.val * q) ((u.val + 1) * q) ×ˢ Finset.Ioc (v.val * q) ((v.val + 1) * q)).filter
        (fun p : ℕ × ℕ =>
          bInd (128 * q) p.1 p.2 ≠ (bVal (u.val + 1) (v.val + 1) : ℝ))).card ≤ 64 * q ^ 2 := by
  have hk_def : ∃ k : ℕ, q = 2 * k := ⟨q / 2, by omega⟩
  obtain ⟨k, rfl⟩ := hk_def
  -- Helper: count `{(r, s) ∈ (0, 2k]^2 : 2r ≤ s} = k^2`
  have htri_le : ((Finset.Ioc 0 (2 * k) ×ˢ Finset.Ioc 0 (2 * k)).filter
      (fun p : ℕ × ℕ => 2 * p.1 ≤ p.2)).card = k ^ 2 := by
    have hsum : ((Finset.Ioc 0 (2 * k) ×ˢ Finset.Ioc 0 (2 * k)).filter
        (fun p : ℕ × ℕ => 2 * p.1 ≤ p.2)).card =
        ∑ r ∈ Finset.Ioc 0 (2 * k), ((Finset.Ioc 0 (2 * k)).filter (fun s => 2 * r ≤ s)).card := by
      rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [hsum]
    have hrow : ∀ r ∈ Finset.Ioc 0 (2 * k),
        ((Finset.Ioc 0 (2 * k)).filter (fun s => 2 * r ≤ s)).card =
          if r ≤ k then 2 * (k - r) + 1 else 0 := by
      intro r hr
      have hr' := Finset.mem_Ioc.mp hr
      by_cases hle : r ≤ k
      · rw [ite_eq_left hle]
        have heq : (Finset.Ioc 0 (2 * k)).filter (fun s => 2 * r ≤ s) =
            Finset.Icc (2 * r) (2 * k) := by
          ext s; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]; omega
        rw [heq, Nat.card_Icc]; omega
      · rw [ite_eq_right hle]
        have heq : (Finset.Ioc 0 (2 * k)).filter (fun s => 2 * r ≤ s) = ∅ := by
          ext s; simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.notMem_empty, iff_false]; omega
        rw [heq, Finset.card_empty]
    rw [Finset.sum_congr rfl hrow]
    have hred : ∑ r ∈ Finset.Ioc 0 (2 * k), (if r ≤ k then 2 * (k - r) + 1 else 0) =
        ∑ i ∈ Finset.range k, (2 * i + 1) := by
      induction k with
      | zero => simp
      | succ m ih =>
        have hsplit : Finset.Ioc 0 (2 * (m + 1)) =
            Finset.Ioc 0 (m + 1) ∪ Finset.Ioc (m + 1) (2 * (m + 1)) := by
          ext r; simp only [Finset.mem_union, Finset.mem_Ioc]; omega
        have hdisj : Disjoint (Finset.Ioc 0 (m + 1)) (Finset.Ioc (m + 1) (2 * (m + 1))) := by
          rw [Finset.disjoint_left]; intro r h1 h2
          have := Finset.mem_Ioc.mp h1; have := Finset.mem_Ioc.mp h2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have hzero : ∑ r ∈ Finset.Ioc (m + 1) (2 * (m + 1)),
            (if r ≤ m + 1 then 2 * (m + 1 - r) + 1 else 0) = 0 :=
          Finset.sum_eq_zero fun r hr => ite_eq_right (by have := Finset.mem_Ioc.mp hr; omega)
        rw [hzero, add_zero]
        have heq1 : ∑ r ∈ Finset.Ioc 0 (m + 1), (if r ≤ m + 1 then 2 * (m + 1 - r) + 1 else 0) =
            ∑ r ∈ Finset.range (m + 1), (2 * (m - r) + 1) := by
          rw [show Finset.Ioc 0 (m + 1) = (Finset.range (m + 1)).image (· + 1) by
            ext r; simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
            exact ⟨fun ⟨h1, h2⟩ => ⟨r - 1, by omega, by omega⟩, fun ⟨a, ha, hr⟩ => by omega⟩]
          rw [Finset.sum_image (by intro a _ b _ h; dsimp at h; omega)]
          refine Finset.sum_congr rfl fun r hr => ?_
          have := Finset.mem_range.mp hr
          rw [ite_eq_left (by omega)]
          congr 2; omega
        rw [heq1, ← Finset.sum_range_reflect (fun i => 2 * i + 1) (m + 1)]
        refine Finset.sum_congr rfl fun r hr => by
          have := Finset.mem_range.mp hr; congr 1
    have hsum_odd : ∀ m : ℕ, ∑ i ∈ Finset.range m, (2 * i + 1) = m ^ 2 := by
      intro m; induction m with
      | zero => simp
      | succ j ih => rw [Finset.sum_range_succ, ih]; ring
    rw [hred, hsum_odd]
  -- Helper: count `{(r, s) ∈ (0, 2k]^2 : 2k + s + 1 ≤ 2r} = k^2` (via bijection `(r, s) ↦ (2k+1-r, 2k+1-s)`)
  have htri_gt : ((Finset.Ioc 0 (2 * k) ×ˢ Finset.Ioc 0 (2 * k)).filter
      (fun p : ℕ × ℕ => 2 * k + p.2 + 1 ≤ 2 * p.1)).card = k ^ 2 := by
    let S1 := (Finset.Ioc 0 (2 * k) ×ˢ Finset.Ioc 0 (2 * k)).filter
      (fun p : ℕ × ℕ => 2 * k + p.2 + 1 ≤ 2 * p.1)
    let S2 := (Finset.Ioc 0 (2 * k) ×ˢ Finset.Ioc 0 (2 * k)).filter
      (fun p : ℕ × ℕ => 2 * p.1 ≤ p.2)
    have hbij : S1.card = S2.card := by
      refine Finset.card_bij (fun p _ => (2 * k + 1 - p.1, 2 * k + 1 - p.2)) ?_ ?_ ?_
      · intro ⟨r, s⟩ hp
        simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hp ⊢
        omega
      · intro ⟨r1, s1⟩ h1 ⟨r2, s2⟩ h2 heq
        simp only [S1, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at h1 h2
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) (by omega)
      · intro ⟨r, s⟩ hp
        simp only [S1, S2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hp ⊢
        exact ⟨(2 * k + 1 - r, 2 * k + 1 - s), by omega, by exact Prod.ext (by omega) (by omega)⟩
    exact hbij.trans htri_le
  -- Bound each block `(u, v)` by lower-boundary mismatch + upper-boundary mismatch
  have hblock : ∀ (u v : Fin 128),
      ((Finset.Ioc (u.val * (2 * k)) ((u.val + 1) * (2 * k)) ×ˢ
        Finset.Ioc (v.val * (2 * k)) ((v.val + 1) * (2 * k))).filter
        (fun p : ℕ × ℕ =>
          bInd (128 * (2 * k)) p.1 p.2 ≠ (bVal (u.val + 1) (v.val + 1) : ℝ))).card ≤
      (if v.val = 2 * u.val ∨ v.val = 2 * u.val + 1 then k ^ 2 else 0) +
      (if v.val + 128 = 2 * u.val ∨ v.val + 128 = 2 * u.val + 1 then k ^ 2 else 0) := by
    intro u v
    let B := Finset.Ioc (u.val * (2 * k)) ((u.val + 1) * (2 * k)) ×ˢ
      Finset.Ioc (v.val * (2 * k)) ((v.val + 1) * (2 * k))
    let Mlo := B.filter (fun p : ℕ × ℕ => (p.2 + 1 ≤ 2 * p.1) ≠ (v.val ≤ 2 * u.val))
    let Mhi := B.filter (fun p : ℕ × ℕ => (2 * p.1 ≤ p.2 + 128 * (2 * k)) ≠ (2 * u.val ≤ v.val + 127))
    have hsub : B.filter (fun p : ℕ × ℕ =>
        bInd (128 * (2 * k)) p.1 p.2 ≠ (bVal (u.val + 1) (v.val + 1) : ℝ)) ⊆ Mlo ∪ Mhi := by
      intro p hp
      obtain ⟨hpB, hne⟩ := Finset.mem_filter.mp hp
      rw [Finset.mem_union]
      by_contra hboth
      have h1 : (p.2 + 1 ≤ 2 * p.1) ↔ (v.val ≤ 2 * u.val) := by
        by_contra hn
        exact hboth (Or.inl (Finset.mem_filter.mpr ⟨hpB, fun he => hn (he ▸ Iff.rfl)⟩))
      have h2 : (2 * p.1 ≤ p.2 + 128 * (2 * k)) ↔ (2 * u.val ≤ v.val + 127) := by
        by_contra hn
        exact hboth (Or.inr (Finset.mem_filter.mpr ⟨hpB, fun he => hn (he ▸ Iff.rfl)⟩))
      have hval : (v.val + 1 + 1 ≤ 2 * (u.val + 1) ∧ 2 * (u.val + 1) ≤ v.val + 1 + 128) ↔
          (v.val ≤ 2 * u.val ∧ 2 * u.val ≤ v.val + 127) := by
        constructor <;> rintro ⟨a, b⟩ <;> refine ⟨?_, ?_⟩ <;> linarith
      dsimp only [bInd, bVal] at hne
      by_cases hA : p.2 + 1 ≤ 2 * p.1
      · by_cases hB : 2 * p.1 ≤ p.2 + 128 * (2 * k)
        · have hv_ok : v.val ≤ 2 * u.val ∧ 2 * u.val ≤ v.val + 127 := ⟨h1.mp hA, h2.mp hB⟩
          have hv_ok' := hval.mpr hv_ok
          exact hne (by rw [ite_eq_left ⟨hA, hB⟩, ite_eq_left hv_ok']; norm_num)
        · have hv_no : ¬(v.val + 1 + 1 ≤ 2 * (u.val + 1) ∧ 2 * (u.val + 1) ≤ v.val + 1 + 128) :=
            fun hc => hB (h2.mpr (hval.mp hc).2)
          exact hne (by rw [ite_eq_right (fun hc => hB hc.2), ite_eq_right hv_no]; norm_num)
      · have hv_no : ¬(v.val + 1 + 1 ≤ 2 * (u.val + 1) ∧ 2 * (u.val + 1) ≤ v.val + 1 + 128) :=
          fun hc => hA (h1.mpr (hval.mp hc).1)
        exact hne (by rw [ite_eq_right (fun hc => hA hc.1), ite_eq_right hv_no]; norm_num)
    have hlo_le : Mlo.card ≤ if v.val = 2 * u.val ∨ v.val = 2 * u.val + 1 then k ^ 2 else 0 := by
      by_cases hv0 : v.val = 2 * u.val
      · simp only [hv0, true_or, ↓reduceIte]
        have hshift : Mlo.card ≤ ((Finset.Ioc 0 (2 * k) ×ˢ Finset.Ioc 0 (2 * k)).filter
            (fun p : ℕ × ℕ => 2 * p.1 ≤ p.2)).card := by
          refine Finset.card_le_card_of_injOn (fun p => (p.1 - u.val * (2 * k), p.2 - v.val * (2 * k))) ?_ ?_
          · intro ⟨i, j⟩ hp
            simp only [Finset.mem_coe, Mlo, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hp ⊢
            obtain ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hne⟩ := hp
            have hi2' : i - u.val * (2 * k) ≤ 2 * k := by rw [add_mul, one_mul] at hi2; omega
            have hj2' : j - v.val * (2 * k) ≤ 2 * k := by rw [add_mul, one_mul] at hj2; omega
            refine ⟨⟨⟨by omega, hi2'⟩, ⟨by omega, hj2'⟩⟩, ?_⟩
            have hv_ok : v.val ≤ 2 * u.val := by omega
            have hlt_i : 2 * i ≤ j := by
              by_contra hn; exact hne (by simp [show j + 1 ≤ 2 * i by omega, hv_ok])
            have hstep : v.val * (2 * k) = 2 * u.val * (2 * k) := by rw [hv0]
            have hsub_i : i = u.val * (2 * k) + (i - u.val * (2 * k)) := by omega
            have hsub_j : j = v.val * (2 * k) + (j - v.val * (2 * k)) := by omega
            linarith
          · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
            simp only [Finset.mem_coe, Mlo, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at h1 h2
            simp only [Prod.mk.injEq] at heq
            exact Prod.ext (by omega) (by omega)
        exact hshift.trans_eq htri_le
      · by_cases hv1 : v.val = 2 * u.val + 1
        · simp only [hv1, or_true, ↓reduceIte]
          have hshift : Mlo.card ≤ ((Finset.Ioc 0 (2 * k) ×ˢ Finset.Ioc 0 (2 * k)).filter
              (fun p : ℕ × ℕ => 2 * k + p.2 + 1 ≤ 2 * p.1)).card := by
            refine Finset.card_le_card_of_injOn (fun p => (p.1 - u.val * (2 * k), p.2 - v.val * (2 * k))) ?_ ?_
            · intro ⟨i, j⟩ hp
              simp only [Finset.mem_coe, Mlo, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hp ⊢
              obtain ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hne⟩ := hp
              have hi2' : i - u.val * (2 * k) ≤ 2 * k := by rw [add_mul, one_mul] at hi2; omega
              have hj2' : j - v.val * (2 * k) ≤ 2 * k := by rw [add_mul, one_mul] at hj2; omega
              refine ⟨⟨⟨by omega, hi2'⟩, ⟨by omega, hj2'⟩⟩, ?_⟩
              have hnot_v : ¬(v.val ≤ 2 * u.val) := by omega
              have hle_i : j + 1 ≤ 2 * i := by
                by_contra hn; exact hne (by simp [hn, hnot_v])
              have hstep : v.val * (2 * k) = 2 * u.val * (2 * k) + 2 * k := by rw [hv1]; ring
              have hsub_i : i = u.val * (2 * k) + (i - u.val * (2 * k)) := by omega
              have hsub_j : j = v.val * (2 * k) + (j - v.val * (2 * k)) := by omega
              linarith
            · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
              simp only [Finset.mem_coe, Mlo, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at h1 h2
              simp only [Prod.mk.injEq] at heq
              exact Prod.ext (by omega) (by omega)
          exact hshift.trans_eq htri_gt
        · simp only [hv0, hv1, or_self, ↓reduceIte]
          have hempty : Mlo = ∅ := by
            ext ⟨i, j⟩
            simp only [Mlo, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc,
              Finset.notMem_empty, iff_false]
            rintro ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hne⟩
            have hle_or : v.val < 2 * u.val ∨ 2 * u.val + 1 < v.val := by omega
            rcases hle_or with h | h
            · have : j + 1 ≤ 2 * i := by nlinarith
              have : v.val ≤ 2 * u.val := by omega
              exact hne (by simp [‹j + 1 ≤ 2 * i›, ‹v.val ≤ 2 * u.val›])
            · have : ¬(j + 1 ≤ 2 * i) := by
                have : (2 * u.val + 2) * (2 * k) ≤ v.val * (2 * k) := Nat.mul_le_mul_right _ (by omega)
                nlinarith
              have : ¬(v.val ≤ 2 * u.val) := by omega
              exact hne (by simp [‹¬(j + 1 ≤ 2 * i)›, ‹¬(v.val ≤ 2 * u.val)›])
          simp [hempty]
    have hhi_le : Mhi.card ≤
        if v.val + 128 = 2 * u.val ∨ v.val + 128 = 2 * u.val + 1 then k ^ 2 else 0 := by
      by_cases hv0 : v.val + 128 = 2 * u.val
      · simp only [hv0, true_or, ↓reduceIte]
        have hshift : Mhi.card ≤ ((Finset.Ioc 0 (2 * k) ×ˢ Finset.Ioc 0 (2 * k)).filter
            (fun p : ℕ × ℕ => 2 * p.1 ≤ p.2)).card := by
          refine Finset.card_le_card_of_injOn (fun p => (p.1 - u.val * (2 * k), p.2 - v.val * (2 * k))) ?_ ?_
          · intro ⟨i, j⟩ hp
            simp only [Finset.mem_coe, Mhi, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hp ⊢
            obtain ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hne⟩ := hp
            have hi2' : i - u.val * (2 * k) ≤ 2 * k := by rw [add_mul, one_mul] at hi2; omega
            have hj2' : j - v.val * (2 * k) ≤ 2 * k := by rw [add_mul, one_mul] at hj2; omega
            refine ⟨⟨⟨by omega, hi2'⟩, ⟨by omega, hj2'⟩⟩, ?_⟩
            have hnot_v : ¬(2 * u.val ≤ v.val + 127) := by omega
            have hle_i : 2 * i ≤ j + 128 * (2 * k) := by
              by_contra hn; exact hne (by simp [hn, hnot_v])
            have hstep : v.val * (2 * k) + 128 * (2 * k) = 2 * u.val * (2 * k) := by
              have : (v.val + 128) * (2 * k) = (2 * u.val) * (2 * k) := congrArg (· * (2 * k)) hv0
              linarith
            have hsub_i : i = u.val * (2 * k) + (i - u.val * (2 * k)) := by omega
            have hsub_j : j = v.val * (2 * k) + (j - v.val * (2 * k)) := by omega
            linarith
          · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
            simp only [Finset.mem_coe, Mhi, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at h1 h2
            simp only [Prod.mk.injEq] at heq
            exact Prod.ext (by omega) (by omega)
        exact hshift.trans_eq htri_le
      · by_cases hv1 : v.val + 128 = 2 * u.val + 1
        · simp only [hv1, or_true, ↓reduceIte]
          have hshift : Mhi.card ≤ ((Finset.Ioc 0 (2 * k) ×ˢ Finset.Ioc 0 (2 * k)).filter
              (fun p : ℕ × ℕ => 2 * k + p.2 + 1 ≤ 2 * p.1)).card := by
            refine Finset.card_le_card_of_injOn (fun p => (p.1 - u.val * (2 * k), p.2 - v.val * (2 * k))) ?_ ?_
            · intro ⟨i, j⟩ hp
              simp only [Finset.mem_coe, Mhi, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hp ⊢
              obtain ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hne⟩ := hp
              have hi2' : i - u.val * (2 * k) ≤ 2 * k := by rw [add_mul, one_mul] at hi2; omega
              have hj2' : j - v.val * (2 * k) ≤ 2 * k := by rw [add_mul, one_mul] at hj2; omega
              refine ⟨⟨⟨by omega, hi2'⟩, ⟨by omega, hj2'⟩⟩, ?_⟩
              have hv_ok : 2 * u.val ≤ v.val + 127 := by omega
              have hnot_i : ¬(2 * i ≤ j + 128 * (2 * k)) := by
                intro hi; exact hne (by simp [hi, hv_ok])
              have hstep : v.val * (2 * k) + 128 * (2 * k) = 2 * u.val * (2 * k) + 2 * k := by
                have : (v.val + 128) * (2 * k) = (2 * u.val + 1) * (2 * k) := congrArg (· * (2 * k)) hv1
                linarith
              have hsub_i : i = u.val * (2 * k) + (i - u.val * (2 * k)) := by omega
              have hsub_j : j = v.val * (2 * k) + (j - v.val * (2 * k)) := by omega
              linarith
            · intro ⟨i1, j1⟩ h1 ⟨i2, j2⟩ h2 heq
              simp only [Finset.mem_coe, Mhi, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at h1 h2
              simp only [Prod.mk.injEq] at heq
              exact Prod.ext (by omega) (by omega)
          exact hshift.trans_eq htri_gt
        · simp only [hv0, hv1, or_self, ↓reduceIte]
          have hempty : Mhi = ∅ := by
            ext ⟨i, j⟩
            simp only [Mhi, B, Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc,
              Finset.notMem_empty, iff_false]
            rintro ⟨⟨⟨hi1, hi2⟩, ⟨hj1, hj2⟩⟩, hne⟩
            have hle_or : 2 * u.val < v.val + 127 ∨ v.val + 128 < 2 * u.val := by omega
            rcases hle_or with h | h
            · have : 2 * i ≤ j + 128 * (2 * k) := by nlinarith
              have : 2 * u.val ≤ v.val + 127 := by omega
              exact hne (by simp [‹2 * i ≤ j + 128 * (2 * k)›, ‹2 * u.val ≤ v.val + 127›])
            · have : ¬(2 * i ≤ j + 128 * (2 * k)) := by nlinarith
              have : ¬(2 * u.val ≤ v.val + 127) := by omega
              exact hne (by simp [‹¬(2 * i ≤ j + 128 * (2 * k))›, ‹¬(2 * u.val ≤ v.val + 127)›])
          simp [hempty]
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add hlo_le hhi_le))
  -- Sum over all (u, v) ∈ Fin 128 × Fin 128: exactly 256 indicator hits = 256 * k^2 = 64 * (2k)^2!
  have hcount : ∑ u : Fin 128, ∑ v : Fin 128,
      ((if v.val = 2 * u.val ∨ v.val = 2 * u.val + 1 then (1 : ℕ) else 0) +
       (if v.val + 128 = 2 * u.val ∨ v.val + 128 = 2 * u.val + 1 then (1 : ℕ) else 0)) = 256 := by
    decide +kernel
  calc _ ≤ ∑ u : Fin 128, ∑ v : Fin 128,
          ((if v.val = 2 * u.val ∨ v.val = 2 * u.val + 1 then k ^ 2 else 0) +
           (if v.val + 128 = 2 * u.val ∨ v.val + 128 = 2 * u.val + 1 then k ^ 2 else 0)) :=
        Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => hblock u v
    _ = (∑ u : Fin 128, ∑ v : Fin 128,
          ((if v.val = 2 * u.val ∨ v.val = 2 * u.val + 1 then 1 else 0) +
           (if v.val + 128 = 2 * u.val ∨ v.val + 128 = 2 * u.val + 1 then 1 else 0))) * k ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
    _ = 256 * k ^ 2 := by rw [hcount]
    _ = 64 * (2 * k) ^ 2 := by ring

/-- Partition of `Finset.Icc 1 (128 * q)` into 128 disjoint blocks of size `q`. -/
lemma sum_blocks_Icc (q : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.Icc 1 (128 * q), f i =
      ∑ u : Fin 128, ∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q), f i := by
  have hpart : Finset.Icc 1 (128 * q) =
      (Finset.univ : Finset (Fin 128)).biUnion (fun u => Finset.Ioc (u.val * q) ((u.val + 1) * q)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩
      have hqpos : 0 < q := by by_contra h; push Not at h; interval_cases q; omega
      refine ⟨⟨(i - 1) / q, by
        have := Nat.div_lt_of_lt_mul (show i - 1 < q * 128 by omega)
        exact this⟩, ?_, ?_⟩
      · have := Nat.div_mul_le_self (i - 1) q
        dsimp only; omega
      · have hdiv := Nat.div_add_mod (i - 1) q
        have hmod := Nat.mod_lt (i - 1) hqpos
        dsimp only; rw [Nat.add_mul, one_mul, mul_comm ((i - 1) / q) q]; omega
    · rintro ⟨u, h1, h2⟩
      refine ⟨by omega, ?_⟩
      have : (u.val + 1) * q ≤ 128 * q := Nat.mul_le_mul_right q u.isLt
      omega
  have hdisj : ((Finset.univ : Finset (Fin 128)) : Set (Fin 128)).PairwiseDisjoint
      (fun u => Finset.Ioc (u.val * q) ((u.val + 1) * q)) := by
    intro u _ v _ huv
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Ioc] at hi1 hi2
    have hne : u.val ≠ v.val := fun h => huv (Fin.ext h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (u.val + 1) * q ≤ v.val * q := Nat.mul_le_mul_right q (by omega)
      omega
    · have : (v.val + 1) * q ≤ u.val * q := Nat.mul_le_mul_right q (by omega)
      omega
  rw [hpart, Finset.sum_biUnion hdisj]

/-- Key quadratic form lower bound for any `n = 128 * q` with `q` even. -/
theorem quad_b_lower_bound (q : ℕ) (hq : q % 2 = 0) (c : ℕ → Bool) :
    -(1 / 128 + 1364 / 16384 : ℝ) * ((128 * q : ℕ) : ℝ) ^ 2 ≤
      ∑ i ∈ Finset.Icc 1 (128 * q), ∑ j ∈ Finset.Icc 1 (128 * q),
        (bInd (128 * q) i j + bInd (128 * q) j i) * spin c i * spin c j := by
  by_cases hq0 : q = 0
  · subst hq0; simp
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (Nat.pos_of_ne_zero hq0)
  let x : Fin 128 → ℝ := fun u =>
    (∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q), spin c i) / q
  have hx_le : ∀ u : Fin 128, x u ^ 2 ≤ 1 := by
    intro u
    have hsum : |∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q), spin c i| ≤ q := by
      calc |∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q), spin c i|
          ≤ ∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q), |spin c i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _ ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun i _ => abs_spin c i
        _ = q := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
          exact_mod_cast (by ring_nf; omega : (u.val + 1) * q - u.val * q = q)
    have habs : |x u| ≤ 1 := by
      dsimp only [x]
      rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos]
      exact hsum
    have h := abs_le.mp habs
    nlinarith
  have hpsd := prs_quad_lower_bound x hx_le
  have hblk_val :
      (q : ℝ) ^ 2 * (∑ u : Fin 128, ∑ v : Fin 128, (aVal u.val v.val : ℝ) * x u * x v) =
      ∑ u : Fin 128, ∑ v : Fin 128,
        ∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q),
        ∑ j ∈ Finset.Ioc (v.val * q) ((v.val + 1) * q),
          ((bVal (u.val + 1) (v.val + 1) : ℝ) + (bVal (v.val + 1) (u.val + 1) : ℝ)) *
            spin c i * spin c j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have hne : (q : ℝ) ≠ 0 := ne_of_gt hq_pos
    have hprod : (q : ℝ) ^ 2 * ((aVal u.val v.val : ℝ) * x u * x v) =
        (aVal u.val v.val : ℝ) *
          (∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q), spin c i) *
          (∑ j ∈ Finset.Ioc (v.val * q) ((v.val + 1) * q), spin c j) := by
      dsimp only [x]; field_simp
    rw [hprod]
    simp only [aVal, Int.cast_add]
    rw [Finset.mul_sum]
    calc ∑ j ∈ Finset.Ioc (v.val * q) ((v.val + 1) * q),
          ((bVal (u.val + 1) (v.val + 1) : ℝ) + (bVal (v.val + 1) (u.val + 1) : ℝ)) *
            (∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q), spin c i) * spin c j
        = ∑ j ∈ Finset.Ioc (v.val * q) ((v.val + 1) * q),
            ∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q),
              ((bVal (u.val + 1) (v.val + 1) : ℝ) + (bVal (v.val + 1) (u.val + 1) : ℝ)) *
                spin c i * spin c j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = _ := Finset.sum_comm
  have hactual :
      ∑ i ∈ Finset.Icc 1 (128 * q), ∑ j ∈ Finset.Icc 1 (128 * q),
        (bInd (128 * q) i j + bInd (128 * q) j i) * spin c i * spin c j =
      ∑ u : Fin 128, ∑ v : Fin 128,
        ∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q),
        ∑ j ∈ Finset.Ioc (v.val * q) ((v.val + 1) * q),
          (bInd (128 * q) i j + bInd (128 * q) j i) * spin c i * spin c j := by
    rw [sum_blocks_Icc q]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [show (∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q),
          ∑ j ∈ Finset.Icc 1 (128 * q),
            (bInd (128 * q) i j + bInd (128 * q) j i) * spin c i * spin c j) =
        ∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q),
          ∑ v : Fin 128, ∑ j ∈ Finset.Ioc (v.val * q) ((v.val + 1) * q),
            (bInd (128 * q) i j + bInd (128 * q) j i) * spin c i * spin c j from
      Finset.sum_congr rfl fun i _ => sum_blocks_Icc q _]
    exact Finset.sum_comm
  have hdiff_b :
      |∑ u : Fin 128, ∑ v : Fin 128,
        ∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q),
        ∑ j ∈ Finset.Ioc (v.val * q) ((v.val + 1) * q),
          (bInd (128 * q) i j - (bVal (u.val + 1) (v.val + 1) : ℝ)) * spin c i * spin c j| ≤
        64 * (q : ℝ) ^ 2 := by
    have hmism_real : ∑ u : Fin 128, ∑ v : Fin 128,
        (((Finset.Ioc (u.val * q) ((u.val + 1) * q) ×ˢ
          Finset.Ioc (v.val * q) ((v.val + 1) * q)).filter
          (fun p : ℕ × ℕ =>
            bInd (128 * q) p.1 p.2 ≠ (bVal (u.val + 1) (v.val + 1) : ℝ))).card : ℝ) ≤
        64 * (q : ℝ) ^ 2 := by
      exact_mod_cast total_b_mismatch_le q hq
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum fun u _ => Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans ?_ hmism_real
    refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hprod_sum :
        ∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q),
        ∑ j ∈ Finset.Ioc (v.val * q) ((v.val + 1) * q),
          |(bInd (128 * q) i j - (bVal (u.val + 1) (v.val + 1) : ℝ)) * spin c i * spin c j| ≤
        ∑ p ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q) ×ˢ
          Finset.Ioc (v.val * q) ((v.val + 1) * q),
          (if bInd (128 * q) p.1 p.2 ≠ (bVal (u.val + 1) (v.val + 1) : ℝ) then (1 : ℝ) else 0) := by
      rw [Finset.sum_product]
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul, abs_mul, abs_spin, abs_spin, mul_one, mul_one]
      by_cases heq : bInd (128 * q) i j = (bVal (u.val + 1) (v.val + 1) : ℝ)
      · simp [heq]
      · simp only [ne_eq, heq, not_false_eq_true, ↓reduceIte]
        dsimp only [bInd, bVal]
        split_ifs <;> norm_num
    refine hprod_sum.trans_eq ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hdiff_sym :
      ∑ u : Fin 128, ∑ v : Fin 128,
        ∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q),
        ∑ j ∈ Finset.Ioc (v.val * q) ((v.val + 1) * q),
          (bInd (128 * q) j i - (bVal (v.val + 1) (u.val + 1) : ℝ)) * spin c i * spin c j =
      ∑ u : Fin 128, ∑ v : Fin 128,
        ∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q),
        ∑ j ∈ Finset.Ioc (v.val * q) ((v.val + 1) * q),
          (bInd (128 * q) i j - (bVal (u.val + 1) (v.val + 1) : ℝ)) * spin c i * spin c j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
  have hdiff_total :
      (∑ i ∈ Finset.Icc 1 (128 * q), ∑ j ∈ Finset.Icc 1 (128 * q),
        (bInd (128 * q) i j + bInd (128 * q) j i) * spin c i * spin c j) -
      (q : ℝ) ^ 2 * (∑ u : Fin 128, ∑ v : Fin 128, (aVal u.val v.val : ℝ) * x u * x v) =
      2 * ∑ u : Fin 128, ∑ v : Fin 128,
        ∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q),
        ∑ j ∈ Finset.Ioc (v.val * q) ((v.val + 1) * q),
          (bInd (128 * q) i j - (bVal (u.val + 1) (v.val + 1) : ℝ)) * spin c i * spin c j := by
    have hdiff_2 : 2 * ∑ u : Fin 128, ∑ v : Fin 128,
        ∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q),
        ∑ j ∈ Finset.Ioc (v.val * q) ((v.val + 1) * q),
          (bInd (128 * q) i j - (bVal (u.val + 1) (v.val + 1) : ℝ)) * spin c i * spin c j =
      (∑ u : Fin 128, ∑ v : Fin 128,
        ∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q),
        ∑ j ∈ Finset.Ioc (v.val * q) ((v.val + 1) * q),
          (bInd (128 * q) i j - (bVal (u.val + 1) (v.val + 1) : ℝ)) * spin c i * spin c j) +
      (∑ u : Fin 128, ∑ v : Fin 128,
        ∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q),
        ∑ j ∈ Finset.Ioc (v.val * q) ((v.val + 1) * q),
          (bInd (128 * q) j i - (bVal (v.val + 1) (u.val + 1) : ℝ)) * spin c i * spin c j) := by
      rw [two_mul, hdiff_sym]
    rw [hactual, hblk_val, ← Finset.sum_sub_distrib, hdiff_2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hlb1 : -64 * (q : ℝ) ^ 2 ≤
      ∑ u : Fin 128, ∑ v : Fin 128,
        ∑ i ∈ Finset.Ioc (u.val * q) ((u.val + 1) * q),
        ∑ j ∈ Finset.Ioc (v.val * q) ((v.val + 1) * q),
          (bInd (128 * q) i j - (bVal (u.val + 1) (v.val + 1) : ℝ)) * spin c i * spin c j := by
    linarith [(abs_le.mp hdiff_b).1]
  have hlb2 : -1364 * (q : ℝ) ^ 2 ≤
      (q : ℝ) ^ 2 * (∑ u : Fin 128, ∑ v : Fin 128, (aVal u.val v.val : ℝ) * x u * x v) := by
    nlinarith [sq_nonneg (q : ℝ)]
  have hconst : -(1 / 128 + 1364 / 16384 : ℝ) * ((128 * q : ℕ) : ℝ) ^ 2 =
      -128 * (q : ℝ) ^ 2 - 1364 * (q : ℝ) ^ 2 := by push_cast; ring
  linarith

/-- Finite-`n` PRS08 lower bound for `n = 128 * q` (`q` even):
`monoCount 3 n c ≥ (1675 / 32768) * n^2 - n`. -/
theorem monoCount_lower_even (q : ℕ) (hq : q % 2 = 0) (c : ℕ → Bool) :
    (1675 / 32768 : ℝ) * ((128 * q : ℕ) : ℝ) ^ 2 - ((128 * q : ℕ) : ℝ) ≤
      (((Finset.Icc 1 (128 * q) ×ˢ Finset.Icc 1 (128 * q)).filter fun p : ℕ × ℕ =>
        p.1 + 2 * p.2 ≤ 128 * q ∧ c (p.1 + p.2) = c p.1 ∧ c (p.1 + 2 * p.2) = c p.1).card : ℝ) := by
  set n := 128 * q
  let U := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ => p.1 < p.2 ∧ (p.1 + p.2) % 2 = 0
  let P := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ =>
    p.1 + 2 * p.2 ≤ n ∧ c (p.1 + p.2) = c p.1 ∧ c (p.1 + 2 * p.2) = c p.1
  have h4P : 4 * (P.card : ℝ) =
      ∑ p ∈ U, (1 + spin c p.1 * spin c p.2 +
        spin c p.1 * spin c ((p.1 + p.2) / 2) +
        spin c ((p.1 + p.2) / 2) * spin c p.2) := by
    have h1 : ∑ p ∈ U, (if c ((p.1 + p.2) / 2) = c p.1 ∧ c p.2 = c p.1 then (4 : ℝ) else 0) =
        4 * (P.card : ℝ) := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
      congr 2
      refine Finset.card_bij (fun p _ => (p.1, (p.2 - p.1) / 2)) ?_ ?_ ?_
      · intro ⟨x, z⟩ hp
        simp only [U, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        refine ⟨⟨⟨hp.1.1.1.1, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, ?_, ?_⟩
        · have : x + (z - x) / 2 = (x + z) / 2 := by omega
          rw [this]; exact hp.2.1
        · have : x + 2 * ((z - x) / 2) = z := by omega
          rw [this]; exact hp.2.2
      · intro ⟨x1, z1⟩ h1 ⟨x2, z2⟩ h2 heq
        simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.1 (by omega)
      · intro ⟨a, d⟩ hp
        simp only [U, P, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        refine ⟨(a, a + 2 * d), ⟨⟨⟨⟨hp.1.1.1, by omega⟩, ⟨by omega, hp.2.1⟩⟩, by omega, by omega⟩, ?_, ?_⟩,
          Prod.ext rfl (by omega)⟩
        · have : (a + (a + 2 * d)) / 2 = a + d := by omega
          rw [this]; exact hp.2.2.1
        · exact hp.2.2.2
    rw [← h1]
    exact Finset.sum_congr rfl fun p _ => four_mono_eq c p.1 ((p.1 + p.2) / 2) p.2
  have hsum_split : 4 * (P.card : ℝ) =
      (U.card : ℝ) +
      (∑ p ∈ U, spin c p.1 * spin c p.2) +
      (∑ p ∈ U, (spin c p.1 * spin c ((p.1 + p.2) / 2) +
        spin c ((p.1 + p.2) / 2) * spin c p.2)) := by
    rw [h4P]
    simp_rw [add_assoc, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  -- 1. Same-parity pairs `E = {(x, z) ∈ [1,n]^2 : (x+z) % 2 = 0}`
  let E := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ => (p.1 + p.2) % 2 = 0
  have hE_card : (n : ℝ) ^ 2 / 2 ≤ (E.card : ℝ) := by
    let E0 := (Finset.Icc 1 n).filter (fun x => x % 2 = 0)
    let E1 := (Finset.Icc 1 n).filter (fun x => x % 2 = 1)
    have hdisj : Disjoint (E0 ×ˢ E0) (E1 ×ˢ E1) := by
      rw [Finset.disjoint_left]; intro ⟨x, z⟩ h1 h2
      have := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
      have := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
      omega
    have hE_eq : E = (E0 ×ˢ E0) ∪ (E1 ×ˢ E1) := by
      ext ⟨x, z⟩
      simp only [E, E0, E1, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨hx, hz⟩, hp⟩; by_cases h : x % 2 = 0
        · exact Or.inl ⟨⟨hx, h⟩, ⟨hz, by omega⟩⟩
        · exact Or.inr ⟨⟨hx, by omega⟩, ⟨hz, by omega⟩⟩
      · rintro (⟨⟨hx, h1⟩, ⟨hz, h2⟩⟩ | ⟨⟨hx, h1⟩, ⟨hz, h2⟩⟩) <;> exact ⟨⟨hx, hz⟩, by omega⟩
    have hE_c : E.card = E0.card ^ 2 + E1.card ^ 2 := by
      rw [hE_eq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product, sq, sq]
    have hsum_c : E0.card + E1.card = n := by
      have hd : Disjoint E0 E1 := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hu : E0 ∪ E1 = Finset.Icc 1 n := by
        ext x; simp only [E0, E1, Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => h.elim (fun a => a.1) (fun a => a.1), fun hx => by
          by_cases h : x % 2 = 0
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, by omega⟩⟩
      rw [← Finset.card_union_of_disjoint hd, hu, Nat.card_Icc]; omega
    have hR : (E.card : ℝ) = (E0.card : ℝ) ^ 2 + (E1.card : ℝ) ^ 2 := by exact_mod_cast hE_c
    have hSR : (E0.card : ℝ) + (E1.card : ℝ) = (n : ℝ) := by exact_mod_cast hsum_c
    nlinarith [sq_nonneg ((E0.card : ℝ) - (E1.card : ℝ))]
  have hU_card : (n : ℝ) ^ 2 / 4 - (n : ℝ) / 2 ≤ (U.card : ℝ) := by
    have h2U : 2 * U.card + n = E.card := by
      let Ugt := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ => p.2 < p.1 ∧ (p.1 + p.2) % 2 = 0
      let D := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ => p.1 = p.2
      have hgt : Ugt.card = U.card := by
        refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
        · intro ⟨x, z⟩ hp
          simp only [U, Ugt, Finset.mem_filter, Finset.mem_product, Prod.swap] at hp ⊢
          exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, by rw [add_comm]; exact hp.2.2⟩
        · intro a _ b _ h; exact Prod.swap_injective h
        · intro ⟨x, z⟩ hp
          simp only [U, Ugt, Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨(z, x), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, by rw [add_comm]; exact hp.2.2⟩, rfl⟩
      have hD : D.card = n := by
        have heq : D = (Finset.Icc 1 n).image (fun x => (x, x)) := by
          ext ⟨x, z⟩; simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
          exact ⟨fun ⟨⟨h1, _⟩, he⟩ => ⟨x, h1, rfl, he⟩, fun ⟨a, ha, h1, h2⟩ => by subst h1; subst h2; exact ⟨⟨ha, ha⟩, rfl⟩⟩
        rw [heq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Nat.card_Icc]; omega
      have hunion : E = U ∪ Ugt ∪ D := by
        ext ⟨x, z⟩; simp only [E, U, Ugt, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨hxz, hp⟩
          rcases lt_trichotomy x z with h | h | h
          · exact Or.inl (Or.inl ⟨hxz, h, hp⟩)
          · exact Or.inr ⟨hxz, h⟩
          · exact Or.inl (Or.inr ⟨hxz, h, hp⟩)
        · rintro ((⟨hxz, _, hp⟩ | ⟨hxz, _, hp⟩) | ⟨hxz, he⟩)
          · exact ⟨hxz, hp⟩
          · exact ⟨hxz, hp⟩
          · exact ⟨hxz, by subst he; omega⟩
      have hd1 : Disjoint U Ugt := by
        rw [Finset.disjoint_left]; intro ⟨x, z⟩ h1 h2
        have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
      have hd2 : Disjoint (U ∪ Ugt) D := by
        rw [Finset.disjoint_left]; intro ⟨x, z⟩ h1 h2
        have he := (Finset.mem_filter.mp h2).2
        rcases Finset.mem_union.mp h1 with h | h
        · have := (Finset.mem_filter.mp h).2.1; omega
        · have := (Finset.mem_filter.mp h).2.1; omega
      rw [hunion, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, hgt, hD]
      omega
    have h2UR : 2 * (U.card : ℝ) + (n : ℝ) = (E.card : ℝ) := by exact_mod_cast h2U
    linarith
  -- 2. `∑_{(x,z)∈U} σ x * σ z ≥ -n/2`
  have hS1_lb : -(n : ℝ) / 2 ≤ ∑ p ∈ U, spin c p.1 * spin c p.2 := by
    let Ugt := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ => p.2 < p.1 ∧ (p.1 + p.2) % 2 = 0
    let D := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ => p.1 = p.2
    have hE_eq : E = U ∪ Ugt ∪ D := by
      ext ⟨x, z⟩; simp only [E, U, Ugt, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨hxz, hp⟩
        rcases lt_trichotomy x z with h | h | h
        · exact Or.inl (Or.inl ⟨hxz, h, hp⟩)
        · exact Or.inr ⟨hxz, h⟩
        · exact Or.inl (Or.inr ⟨hxz, h, hp⟩)
      · rintro ((⟨hxz, _, hp⟩ | ⟨hxz, _, hp⟩) | ⟨hxz, he⟩)
        · exact ⟨hxz, hp⟩
        · exact ⟨hxz, hp⟩
        · exact ⟨hxz, by subst he; omega⟩
    have hd1 : Disjoint U Ugt := by
      rw [Finset.disjoint_left]; intro ⟨x, z⟩ h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    have hd2 : Disjoint (U ∪ Ugt) D := by
      rw [Finset.disjoint_left]; intro ⟨x, z⟩ h1 h2
      have he := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h
      · have := (Finset.mem_filter.mp h).2.1; omega
      · have := (Finset.mem_filter.mp h).2.1; omega
    have hgt : ∑ p ∈ Ugt, spin c p.1 * spin c p.2 = ∑ p ∈ U, spin c p.1 * spin c p.2 := by
      refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ (fun ⟨x, z⟩ _ => by simp [mul_comm])
      · intro ⟨x, z⟩ hp
        simp only [U, Ugt, Finset.mem_filter, Finset.mem_product, Prod.swap] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, by rw [add_comm]; exact hp.2.2⟩
      · intro a _ b _ h; exact Prod.swap_injective h
      · intro ⟨x, z⟩ hp
        simp only [U, Ugt, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨(z, x), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, by rw [add_comm]; exact hp.2.2⟩, rfl⟩
    have hD : ∑ p ∈ D, spin c p.1 * spin c p.2 = (n : ℝ) := by
      have heq : D = (Finset.Icc 1 n).image (fun x => (x, x)) := by
        ext ⟨x, z⟩; simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨h1, _⟩, he⟩ => ⟨x, h1, rfl, he⟩, fun ⟨a, ha, h1, h2⟩ => by subst h1; subst h2; exact ⟨⟨ha, ha⟩, rfl⟩⟩
      rw [heq, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      have : ∀ x ∈ Finset.Icc 1 n, spin c x * spin c x = 1 := fun x _ => by rw [← sq, spin_sq]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have : n + 1 - 1 = n := by omega
      exact_mod_cast this
    have hE_nn : 0 ≤ ∑ p ∈ E, spin c p.1 * spin c p.2 := by
      let E0 := (Finset.Icc 1 n).filter (fun x => x % 2 = 0)
      let E1 := (Finset.Icc 1 n).filter (fun x => x % 2 = 1)
      have hdisj : Disjoint (E0 ×ˢ E0) (E1 ×ˢ E1) := by
        rw [Finset.disjoint_left]; intro ⟨x, z⟩ h1 h2
        have := (Finset.mem_filter.mp (Finset.mem_product.mp h1).1).2
        have := (Finset.mem_filter.mp (Finset.mem_product.mp h2).1).2
        omega
      have hE_p : E = (E0 ×ˢ E0) ∪ (E1 ×ˢ E1) := by
        ext ⟨x, z⟩; simp only [E, E0, E1, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        constructor
        · rintro ⟨⟨hx, hz⟩, hp⟩; by_cases h : x % 2 = 0
          · exact Or.inl ⟨⟨hx, h⟩, ⟨hz, by omega⟩⟩
          · exact Or.inr ⟨⟨hx, by omega⟩, ⟨hz, by omega⟩⟩
        · rintro (⟨⟨hx, h1⟩, ⟨hz, h2⟩⟩ | ⟨⟨hx, h1⟩, ⟨hz, h2⟩⟩) <;> exact ⟨⟨hx, hz⟩, by omega⟩
      rw [hE_p, Finset.sum_union hdisj, Finset.sum_product, Finset.sum_product]
      have hsq : ∀ S : Finset ℕ, ∑ x ∈ S, ∑ z ∈ S, spin c x * spin c z = (∑ x ∈ S, spin c x) ^ 2 := by
        intro S; rw [sq, Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
      rw [hsq E0, hsq E1]
      positivity
    rw [hE_eq, Finset.sum_union hd2, Finset.sum_union hd1, hgt, hD] at hE_nn
    linarith
  -- 3. `∑_{(x,z)∈U} (σ x σ m + σ m σ z) = ∑_{i,j} bInd i j * σ i σ j - n`
  have hS2_eq : 2 * (∑ p ∈ U, (spin c p.1 * spin c ((p.1 + p.2) / 2) +
        spin c ((p.1 + p.2) / 2) * spin c p.2)) =
      (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
        (bInd n i j + bInd n j i) * spin c i * spin c j) - 2 * (n : ℝ) := by
    let Ugt := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ => p.2 < p.1 ∧ (p.1 + p.2) % 2 = 0
    let D := (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ => p.1 = p.2
    have hE_eq : E = U ∪ Ugt ∪ D := by
      ext ⟨x, z⟩; simp only [E, U, Ugt, D, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨hxz, hp⟩
        rcases lt_trichotomy x z with h | h | h
        · exact Or.inl (Or.inl ⟨hxz, h, hp⟩)
        · exact Or.inr ⟨hxz, h⟩
        · exact Or.inl (Or.inr ⟨hxz, h, hp⟩)
      · rintro ((⟨hxz, _, hp⟩ | ⟨hxz, _, hp⟩) | ⟨hxz, he⟩)
        · exact ⟨hxz, hp⟩
        · exact ⟨hxz, hp⟩
        · exact ⟨hxz, by subst he; omega⟩
    have hd1 : Disjoint U Ugt := by
      rw [Finset.disjoint_left]; intro ⟨x, z⟩ h1 h2
      have := (Finset.mem_filter.mp h1).2.1; have := (Finset.mem_filter.mp h2).2.1; omega
    have hd2 : Disjoint (U ∪ Ugt) D := by
      rw [Finset.disjoint_left]; intro ⟨x, z⟩ h1 h2
      have he := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with h | h
      · have := (Finset.mem_filter.mp h).2.1; omega
      · have := (Finset.mem_filter.mp h).2.1; omega
    have hU_sym : ∑ p ∈ U, (spin c p.1 * spin c ((p.1 + p.2) / 2) +
          spin c ((p.1 + p.2) / 2) * spin c p.2) =
        ∑ p ∈ U ∪ Ugt, spin c p.1 * spin c ((p.1 + p.2) / 2) := by
      rw [Finset.sum_union hd1, Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_bij (fun p _ => p.swap) ?_ ?_ ?_ (fun ⟨x, z⟩ _ => by
        simp [Prod.swap, add_comm, mul_comm])
      · intro ⟨x, z⟩ hp
        simp only [U, Ugt, Finset.mem_filter, Finset.mem_product, Prod.swap] at hp ⊢
        exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, by rw [add_comm]; exact hp.2.2⟩
      · intro a _ b _ h; exact Prod.swap_injective h
      · intro ⟨x, z⟩ hp
        simp only [U, Ugt, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨(z, x), ⟨⟨hp.1.2, hp.1.1⟩, hp.2.1, by rw [add_comm]; exact hp.2.2⟩, rfl⟩
    have hD_sum : ∑ p ∈ D, spin c p.1 * spin c ((p.1 + p.2) / 2) = (n : ℝ) := by
      have heq : D = (Finset.Icc 1 n).image (fun x => (x, x)) := by
        ext ⟨x, z⟩; simp only [D, Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
        exact ⟨fun ⟨⟨h1, _⟩, he⟩ => ⟨x, h1, rfl, he⟩, fun ⟨a, ha, h1, h2⟩ => by subst h1; subst h2; exact ⟨⟨ha, ha⟩, rfl⟩⟩
      rw [heq, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).1)]
      have : ∀ x ∈ Finset.Icc 1 n, spin c x * spin c ((x + x) / 2) = 1 := fun x _ => by
        rw [show (x + x) / 2 = x by omega, ← sq, spin_sq]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
      have : n + 1 - 1 = n := by omega
      exact_mod_cast this
    have hE_bij : ∑ p ∈ E, spin c p.1 * spin c ((p.1 + p.2) / 2) =
        ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, bInd n i j * spin c i * spin c j := by
      have hr : ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, bInd n i j * spin c i * spin c j =
          ∑ p ∈ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter (fun p => p.2 + 1 ≤ 2 * p.1 ∧ 2 * p.1 ≤ p.2 + n),
            spin c p.2 * spin c p.1 := by
        rw [Finset.sum_filter, Finset.sum_product]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          dsimp only [bInd]; split_ifs <;> ring
      rw [hr]
      refine Finset.sum_bij (fun p _ => ((p.1 + p.2) / 2, p.1)) ?_ ?_ ?_ (fun ⟨x, z⟩ _ => by simp)
      · intro ⟨x, z⟩ hp
        simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        omega
      · intro ⟨x1, z1⟩ h1 ⟨x2, z2⟩ h2 heq
        simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1 h2
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.2 (by omega)
      · intro ⟨i, j⟩ hp
        simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨(j, 2 * i - j), by omega, by exact Prod.ext (by omega) rfl⟩
    have hsym_b : ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, bInd n j i * spin c i * spin c j =
        ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, bInd n i j * spin c i * spin c j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have htot_b : ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n,
          (bInd n i j + bInd n j i) * spin c i * spin c j =
        2 * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, bInd n i j * spin c i * spin c j := by
      have h2 : 2 * ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, bInd n i j * spin c i * spin c j =
          (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, bInd n i j * spin c i * spin c j) +
          (∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, bInd n j i * spin c i * spin c j) := by
        rw [two_mul, hsym_b]
      rw [h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have hU_eq : ∑ p ∈ E, spin c p.1 * spin c ((p.1 + p.2) / 2) =
        (∑ p ∈ U ∪ Ugt, spin c p.1 * spin c ((p.1 + p.2) / 2)) + (n : ℝ) := by
      rw [hE_eq, Finset.sum_union hd2, hD_sum]
    linarith
  have hQ_lb := quad_b_lower_bound q hq c
  linarith

end Erdos1186LB
