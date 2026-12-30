module

public import Mathlib
public import Solution.CertPlus
public import Solution.CertMinus

@[expose] public section

open scoped BigOperators

namespace Erdos1186Cert

def d4List : List Int := [
  27,22,14,14,13,11,5,2,9,14,20,24,26,29,28,26,
  26,26,26,25,24,23,23,21,22,21,27,30,37,41,48,50,
  54,53,53,53,53,55,59,65,70,76,79,83,84,86,84,81,
  74,69,61,53,49,50,56,61,66,65,61,51,46,46,41,37,
  37,41,46,46,51,61,65,66,61,56,50,49,53,61,69,74,
  81,84,86,84,83,79,76,70,65,59,55,53,53,53,53,54,
  50,48,41,37,30,27,21,22,21,23,23,24,25,26,26,26,
  26,28,29,26,24,20,14,9,2,5,11,13,14,14,22,27
]

def bVal (i j : Nat) : Int :=
  if j + 1 ≤ 2 * i ∧ 2 * i ≤ j + 128 then 1 else 0

def aVal (i j : Nat) : Int :=
  bVal (i + 1) (j + 1) + bVal (j + 1) (i + 1)

def d4Val (i : Nat) : Int :=
  if i < 64 then d4List[i]! else d4List[127 - i]!

def mVal (i j : Nat) : Int :=
  4 * aVal i j + (if i = j then d4Val i else 0)

lemma mVal_symm (i j : Nat) : mVal i j = mVal j i := by
  simp only [mVal, aVal]
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := fun heq => h heq.symm
    simp [h, h', add_comm]

lemma d4Val_centro (i : Fin 128) : d4Val (127 - i.val) = d4Val i.val := by
  unfold d4Val
  by_cases h : i.val < 64
  · have h' : ¬(127 - i.val < 64) := by omega
    simp [h, h', show 127 - (127 - i.val) = i.val by omega]
  · have h' : 127 - i.val < 64 := by omega
    simp [h, h']

lemma mVal_centro (i j : Fin 128) : mVal (127 - i.val) (127 - j.val) = mVal i.val j.val := by
  have hb : ∀ u v : Fin 128,
      bVal (127 - u.val + 1) (127 - v.val + 1) = bVal (u.val + 1) (v.val + 1) := by
    intro u v
    simp only [bVal]
    by_cases h : v.val + 1 + 1 ≤ 2 * (u.val + 1) ∧ 2 * (u.val + 1) ≤ v.val + 1 + 128
    · have h' : 127 - v.val + 1 + 1 ≤ 2 * (127 - u.val + 1) ∧
          2 * (127 - u.val + 1) ≤ 127 - v.val + 1 + 128 := by omega
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : ¬(127 - v.val + 1 + 1 ≤ 2 * (127 - u.val + 1) ∧
          2 * (127 - u.val + 1) ≤ 127 - v.val + 1 + 128) := by omega
      rw [ite_eq_right h', ite_eq_right h]
  simp only [mVal, aVal, hb]
  by_cases h : i.val = j.val
  · have h' : 127 - i.val = 127 - j.val := by omega
    have hd : d4Val (127 - j.val) = d4Val j.val := d4Val_centro j
    rw [ite_eq_left h', ite_eq_left h, h, hd]
  · have h' : 127 - i.val ≠ 127 - j.val := by omega
    rw [ite_eq_right h', ite_eq_right h]

lemma list_map_sum_range {α : Type*} [AddCommMonoid α] (g : Nat → α) (m : Nat) :
    ((List.range m).map g).sum = ∑ k ∈ Finset.range m, g k := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ,
      List.map_singleton, List.sum_singleton]

lemma foldl_add_range (f : Nat → Int) (m : Nat) :
    (List.range m).foldl (fun acc k => acc + f k) 0 = ∑ k : Fin m, f k.val := by
  have h1 : ∀ (l : List Nat) (acc : Int),
      l.foldl (fun a k => a + f k) acc = acc + (l.map f).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; ring
  rw [h1, zero_add, list_map_sum_range, ← Fin.sum_univ_eq_sum_range]

lemma foldl_natAbs_range (f : Nat → Int) (i m : Nat) :
    (((List.range m).foldl (fun acc j => if j == i then acc else acc + (f j).natAbs) 0 : Nat) : ℝ) =
      ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => j.val ≠ i), |(f j.val : ℝ)| := by
  have h1 : ∀ (l : List Nat) (acc : Nat),
      l.foldl (fun a j => if j == i then a else a + (f j).natAbs) acc =
        acc + (l.map fun j => if j = i then 0 else (f j).natAbs).sum := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      by_cases hx : x = i
      · subst hx
        simp only [beq_self_eq_true, ite_true, zero_add]
        exact ih acc
      · have hbx : (x == i) = false := beq_false_of_ne hx
        simp only [hbx, Bool.false_eq_true, ↓reduceIte, hx]
        rw [ih (acc + (f x).natAbs)]
        omega
  rw [h1, zero_add]
  have h2 : ∀ (l : List Nat),
      (((l.map fun j => if j = i then 0 else (f j).natAbs).sum : Nat) : ℝ) =
        (l.map fun j => if j = i then (0 : ℝ) else |(f j : ℝ)|).sum := by
    intro l; induction l with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih]
      congr 1
      by_cases hx : x = i
      · simp [hx]
      · simp only [hx, ↓reduceIte]
        rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  rw [h2, list_map_sum_range, ← Fin.sum_univ_eq_sum_range, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val = i <;> simp [hj]

lemma sum_d4Val : (∑ i : Fin 128, (d4Val i.val : ℝ)) = 5456 := by
  have h : (List.range 128).foldl (fun acc i => acc + d4Val i) 0 = 5456 := by
    decide +kernel
  have hsum : ∑ i : Fin 128, d4Val i.val = 5456 := by
    rw [← foldl_add_range d4Val 128, h]
  rw [show (∑ i : Fin 128, (d4Val i.val : ℝ)) = ((∑ i : Fin 128, d4Val i.val : Int) : ℝ) by
    push_cast; rfl, hsum]
  norm_num

/-- A symmetric diagonally dominant matrix is positive semidefinite. -/
lemma quad_nonneg_of_diagDom {n : ℕ} (E : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, E i j = E j i)
    (hdd : ∀ i, ∑ j ∈ Finset.univ.erase i, |E i j| ≤ E i i)
    (u : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, E i j * u i * u j := by
  have hbound : ∀ i j : Fin n, i ≠ j →
      -(|E i j| * (u i ^ 2 + u j ^ 2)) ≤ 2 * (E i j * u i * u j) := by
    intro i j _
    have h1 : |2 * (E i j * u i * u j)| = |E i j| * (2 * |u i| * |u j|) := by
      rw [abs_mul, abs_mul, abs_mul, show |(2 : ℝ)| = 2 by norm_num]; ring
    have h2 : 2 * |u i| * |u j| ≤ u i ^ 2 + u j ^ 2 := by
      nlinarith [sq_nonneg (|u i| - |u j|), sq_abs (u i), sq_abs (u j)]
    have h3 : |2 * (E i j * u i * u j)| ≤ |E i j| * (u i ^ 2 + u j ^ 2) := by
      rw [h1]; exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    linarith [(abs_le.mp h3).1]
  have hsplit : 2 * (∑ i : Fin n, ∑ j : Fin n, E i j * u i * u j) =
      2 * (∑ i : Fin n, E i i * u i ^ 2) +
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, 2 * (E i j * u i * u j) := by
    have hrow : ∀ i : Fin n, ∑ j : Fin n, E i j * u i * u j =
        E i i * u i ^ 2 + ∑ j ∈ Finset.univ.erase i, E i j * u i * u j := by
      intro i
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      ring_nf
    simp_rw [hrow, Finset.sum_add_distrib]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
  have hsum_lb : -(∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| * (u i ^ 2 + u j ^ 2)) ≤
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, 2 * (E i j * u i * u j) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    exact hbound i j (Finset.ne_of_mem_erase hj).symm
  have hsym_sum : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| * u j ^ 2 =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| * u i ^ 2 := by
    calc ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| * u j ^ 2
        = ∑ i : Fin n, ∑ j : Fin n, (if i ≠ j then |E i j| * u j ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          congr 1; ext j; simp [ne_comm]
      _ = ∑ j : Fin n, ∑ i : Fin n, (if i ≠ j then |E i j| * u j ^ 2 else 0) :=
          Finset.sum_comm
      _ = ∑ j : Fin n, ∑ i ∈ Finset.univ.erase j, |E j i| * u j ^ 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr (by ext i; simp) fun i _ => by rw [hsym i j]
  have hrew : ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, |E i j| * (u i ^ 2 + u j ^ 2) =
      2 * ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |E i j|) * u i ^ 2 := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsym_sum, ← two_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]
  have hdiag : ∑ i : Fin n, (∑ j ∈ Finset.univ.erase i, |E i j|) * u i ^ 2 ≤
      ∑ i : Fin n, E i i * u i ^ 2 :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hdd i) (sq_nonneg _)
  linarith

/-- Any Gram matrix `∑_k f k i * f k j` is positive semidefinite. -/
lemma quad_nonneg_of_gram {n : ℕ} (f : Fin n → Fin n → ℝ) (u : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, f k i * f k j) * u i * u j := by
  have heq : ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, f k i * f k j) * u i * u j =
      ∑ k : Fin n, (∑ i : Fin n, f k i * u i) ^ 2 := by
    calc ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, f k i * f k j) * u i * u j
        = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, (f k i * u i) * (f k j * u j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ i : Fin n, ∑ k : Fin n, ∑ j : Fin n, (f k i * u i) * (f k j * u j) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n, (f k i * u i) * (f k j * u j) :=
          Finset.sum_comm
      _ = ∑ k : Fin n, (∑ i : Fin n, f k i * u i) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [sq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  rw [heq]
  exact Finset.sum_nonneg fun k _ => sq_nonneg _

/-- Generic PSD theorem from a Cholesky factor `col : Array (Array Int)` and kernel diagonal dominance. -/
lemma psd_of_cert (S : Int) (hS : 0 < S)
    (col : Array (Array Int)) (hcol_sz : ∀ i : Fin 64, (col[i.val]!).size ≤ 64)
    (mat dot : Nat → Nat → Int)
    (hdot_def : ∀ i j : Fin 64, dot i.val j.val =
      (List.range (min (col[i.val]!).size (col[j.val]!).size)).foldl
        (fun acc k => acc + (col[i.val]!)[k]! * (col[j.val]!)[k]!) 0)
    (hmat_sym : ∀ i j : Fin 64, mat i.val j.val = mat j.val i.val)
    (hcert : ∀ i : Fin 64,
      (((List.range 64).foldl (fun acc j =>
        if j == i.val then acc else acc + (S * S * mat i.val j - dot i.val j).natAbs) 0 : Nat) : Int) ≤
      S * S * mat i.val i.val - dot i.val i.val)
    (u : Fin 64 → ℝ) :
    0 ≤ ∑ i : Fin 64, ∑ j : Fin 64, (mat i.val j.val : ℝ) * u i * u j := by
  let f : Fin 64 → Fin 64 → ℝ := fun k i =>
    if k.val < (col[i.val]!).size then ((col[i.val]!)[k.val]! : ℝ) else 0
  have hdot_eq : ∀ i j : Fin 64, (dot i.val j.val : ℝ) = ∑ k : Fin 64, f k i * f k j := by
    intro i j
    rw [hdot_def i j, foldl_add_range]
    push_cast
    have hm : min (col[i.val]!).size (col[j.val]!).size ≤ 64 :=
      le_trans (min_le_left _ _) (hcol_sz i)
    rw [Fin.sum_univ_eq_sum_range (fun k => ((col[i.val]!)[k]! : ℝ) * ((col[j.val]!)[k]! : ℝ))]
    symm
    calc ∑ k : Fin 64, f k i * f k j
        = ∑ k ∈ Finset.range 64,
            (if k < (col[i.val]!).size then ((col[i.val]!)[k]! : ℝ) else 0) *
            (if k < (col[j.val]!).size then ((col[j.val]!)[k]! : ℝ) else 0) :=
          Fin.sum_univ_eq_sum_range (fun k =>
            (if k < (col[i.val]!).size then ((col[i.val]!)[k]! : ℝ) else 0) *
            (if k < (col[j.val]!).size then ((col[j.val]!)[k]! : ℝ) else 0)) 64
      _ = ∑ k ∈ Finset.range (min (col[i.val]!).size (col[j.val]!).size),
            ((col[i.val]!)[k]! : ℝ) * ((col[j.val]!)[k]! : ℝ) := by
          rw [← Finset.sum_subset (Finset.range_mono hm)]
          · refine Finset.sum_congr rfl fun k hk => ?_
            have hlt := Finset.mem_range.mp hk
            have hi : k < (col[i.val]!).size := lt_of_lt_of_le hlt (min_le_left _ _)
            have hj : k < (col[j.val]!).size := lt_of_lt_of_le hlt (min_le_right _ _)
            simp [hi, hj]
          · intro k _ hnot
            have hge : min (col[i.val]!).size (col[j.val]!).size ≤ k := by
              rw [Finset.mem_range] at hnot; omega
            by_cases hi : k < (col[i.val]!).size
            · have hj : ¬(k < (col[j.val]!).size) := by omega
              simp [hi, hj]
            · simp [hi]
  let E : Fin 64 → Fin 64 → ℝ := fun i j => ((S * S * mat i.val j.val - dot i.val j.val : Int) : ℝ)
  have hEsym : ∀ i j : Fin 64, E i j = E j i := by
    intro i j
    dsimp only [E]
    rw [hmat_sym i j]
    have hdot_sym : (dot i.val j.val : ℝ) = (dot j.val i.val : ℝ) := by
      rw [hdot_eq i j, hdot_eq j i]
      refine Finset.sum_congr rfl fun k _ => mul_comm _ _
    push_cast
    linarith
  have hEdd : ∀ i : Fin 64, ∑ j ∈ Finset.univ.erase i, |E i j| ≤ E i i := by
    intro i
    have hle : (((List.range 64).foldl (fun acc j =>
        if j == i.val then acc else acc + (S * S * mat i.val j - dot i.val j).natAbs) 0 : Nat) : ℝ) ≤
        ((S * S * mat i.val i.val - dot i.val i.val : Int) : ℝ) := by
      have hcast := Int.cast_le (R := ℝ).mpr (hcert i)
      rwa [Int.cast_natCast] at hcast
    have hfn := foldl_natAbs_range (fun j => S * S * mat i.val j - dot i.val j) i.val 64
    rw [hfn] at hle
    have hsum_eq : ∑ j ∈ Finset.univ.erase i, |E i j| =
        ∑ j ∈ (Finset.univ : Finset (Fin 64)).filter (fun j => j.val ≠ i.val),
          |((S * S * mat i.val j.val - dot i.val j.val : Int) : ℝ)| := by
      refine Finset.sum_congr ?_ fun j _ => rfl
      ext j; simp [Fin.ext_iff]
    rw [hsum_eq]
    exact hle
  have hE_nn : 0 ≤ ∑ i : Fin 64, ∑ j : Fin 64, E i j * u i * u j :=
    quad_nonneg_of_diagDom E hEsym hEdd u
  have hG_nn : 0 ≤ ∑ i : Fin 64, ∑ j : Fin 64, (dot i.val j.val : ℝ) * u i * u j := by
    simp_rw [hdot_eq]; exact quad_nonneg_of_gram f u
  have hS2_pos : (0 : ℝ) < (S : ℝ) * (S : ℝ) := by positivity
  have hcomb : (S : ℝ) * (S : ℝ) * (∑ i : Fin 64, ∑ j : Fin 64, (mat i.val j.val : ℝ) * u i * u j) =
      (∑ i : Fin 64, ∑ j : Fin 64, E i j * u i * u j) +
      (∑ i : Fin 64, ∑ j : Fin 64, (dot i.val j.val : ℝ) * u i * u j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [E]; push_cast; ring
  nlinarith

lemma colPlus_size : ∀ i : Fin 64, (colPlus[i.val]!).size ≤ 64 := by
  have h : (List.range 64).all (fun i => (colPlus[i]!).size ≤ 64) = true := by decide +kernel
  intro i
  exact of_decide_eq_true (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))

lemma colMinus_size : ∀ i : Fin 64, (colMinus[i.val]!).size ≤ 64 := by
  have h : (List.range 64).all (fun i => (colMinus[i]!).size ≤ 64) = true := by decide +kernel
  intro i
  exact of_decide_eq_true (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))

lemma matPlus_eq (i j : Fin 64) : matPlus i.val j.val = mVal i.val j.val + mVal i.val (127 - j.val) := by
  have h : (List.range 64).all (fun i => (List.range 64).all (fun j =>
      matPlus i j == mVal i j + mVal i (127 - j))) = true := by decide +kernel
  have h1 := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have h2 := List.all_eq_true.mp h1 j.val (List.mem_range.mpr j.isLt)
  exact eq_of_beq h2

lemma matMinus_eq (i j : Fin 64) : matMinus i.val j.val = mVal i.val j.val - mVal i.val (127 - j.val) := by
  have h : (List.range 64).all (fun i => (List.range 64).all (fun j =>
      matMinus i j == mVal i j - mVal i (127 - j))) = true := by decide +kernel
  have h1 := List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt)
  have h2 := List.all_eq_true.mp h1 j.val (List.mem_range.mpr j.isLt)
  exact eq_of_beq h2

lemma matPlus_symm (i j : Fin 64) : matPlus i.val j.val = matPlus j.val i.val := by
  rw [matPlus_eq, matPlus_eq, mVal_symm i.val j.val]
  have h := mVal_centro ⟨i.val, by omega⟩ ⟨127 - j.val, by omega⟩
  simp only [show 127 - (127 - j.val) = j.val by omega] at h
  have h2 : mVal i.val (127 - j.val) = mVal j.val (127 - i.val) := by
    rw [← h, mVal_symm]
  rw [h2]

lemma matMinus_symm (i j : Fin 64) : matMinus i.val j.val = matMinus j.val i.val := by
  rw [matMinus_eq, matMinus_eq, mVal_symm i.val j.val]
  have h := mVal_centro ⟨i.val, by omega⟩ ⟨127 - j.val, by omega⟩
  simp only [show 127 - (127 - j.val) = j.val by omega] at h
  have h2 : mVal i.val (127 - j.val) = mVal j.val (127 - i.val) := by
    rw [← h, mVal_symm]
  rw [h2]

theorem prs_quad_plus_nonneg (u : Fin 64 → ℝ) :
    0 ≤ ∑ i : Fin 64, ∑ j : Fin 64, (matPlus i.val j.val : ℝ) * u i * u j :=
  psd_of_cert scalePlus (by norm_num [scalePlus]) colPlus colPlus_size matPlus dotPlus
    (fun _ _ => rfl) matPlus_symm
    (fun i => by
      have h := List.all_eq_true.mp diagDom_Plus i.val (List.mem_range.mpr i.isLt)
      unfold rowCheckPlus errPlus at h
      exact of_decide_eq_true h) u

theorem prs_quad_minus_nonneg (v : Fin 64 → ℝ) :
    0 ≤ ∑ i : Fin 64, ∑ j : Fin 64, (matMinus i.val j.val : ℝ) * v i * v j :=
  psd_of_cert scaleMinus (by norm_num [scaleMinus]) colMinus colMinus_size matMinus dotMinus
    (fun _ _ => rfl) matMinus_symm
    (fun i => by
      have h := List.all_eq_true.mp diagDom_Minus i.val (List.mem_range.mpr i.isLt)
      unfold rowCheckMinus errMinus at h
      exact of_decide_eq_true h) v

/-- Centro-symmetric block diagonalization: `x^T M x ≥ 0` for all `x ∈ ℝ^128`. -/
theorem prs_m_psd (x : Fin 128 → ℝ) :
    0 ≤ ∑ i : Fin 128, ∑ j : Fin 128, (mVal i.val j.val : ℝ) * x i * x j := by
  let lo : Fin 64 → Fin 128 := fun i => ⟨i.val, by omega⟩
  let hi : Fin 64 → Fin 128 := fun i => ⟨127 - i.val, by omega⟩
  let u : Fin 64 → ℝ := fun i => x (lo i) + x (hi i)
  let v : Fin 64 → ℝ := fun i => x (lo i) - x (hi i)
  have hsum128 : ∀ g : Fin 128 → ℝ, ∑ i : Fin 128, g i = ∑ i : Fin 64, (g (lo i) + g (hi i)) := by
    intro g
    let g' : ℕ → ℝ := fun i => if h : i < 128 then g ⟨i, h⟩ else 0
    have hl : ∑ i : Fin 128, g i = ∑ i ∈ Finset.range 128, g' i := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun i _ => by simp [g', i.isLt]
    have hsplit : ∑ i ∈ Finset.range 128, g' i =
        ∑ i ∈ Finset.range 64, g' i + ∑ i ∈ Finset.range 64, g' (64 + i) := by
      simpa using Finset.sum_range_add g' 64 64
    have hrefl : ∑ i ∈ Finset.range 64, g' (64 + i) = ∑ i ∈ Finset.range 64, g' (127 - i) := by
      rw [← Finset.sum_range_reflect (fun i => g' (64 + i)) 64]
      refine Finset.sum_congr rfl fun i hi' => by
        have := Finset.mem_range.mp hi'
        congr 1; omega
    rw [hl, hsplit, hrefl, ← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => by
      simp [g', lo, hi, show i.val < 128 by omega, show 127 - i.val < 128 by omega]
  have hdiag : 2 * (∑ i : Fin 128, ∑ j : Fin 128, (mVal i.val j.val : ℝ) * x i * x j) =
      (∑ i : Fin 64, ∑ j : Fin 64, (matPlus i.val j.val : ℝ) * u i * u j) +
      (∑ i : Fin 64, ∑ j : Fin 64, (matMinus i.val j.val : ℝ) * v i * v j) := by
    rw [hsum128 (fun i => ∑ j : Fin 128, (mVal i.val j.val : ℝ) * x i * x j)]
    simp_rw [hsum128 (fun j => (mVal _ j.val : ℝ) * x _ * x j)]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hc1 : mVal (hi i).val (hi j).val = mVal (lo i).val (lo j).val := mVal_centro (lo i) (lo j)
    have hc2 : mVal (hi i).val (lo j).val = mVal (lo i).val (hi j).val := by
      have := mVal_centro (lo i) (hi j)
      simpa [lo, hi, show 127 - (127 - j.val) = j.val by omega] using this
    rw [matPlus_eq, matMinus_eq]
    dsimp only [lo, hi, u, v] at hc1 hc2 ⊢
    push_cast
    rw [hc1, hc2]
    ring
  have hp := prs_quad_plus_nonneg u
  have hm := prs_quad_minus_nonneg v
  linarith

/-- Key PRS08 SDP lower bound: `x^T A x ≥ -1364` for all `x ∈ [-1, 1]^128`. -/
theorem prs_quad_lower_bound (x : Fin 128 → ℝ) (hx : ∀ i, x i ^ 2 ≤ 1) :
    -(1364 : ℝ) ≤ ∑ i : Fin 128, ∑ j : Fin 128, (aVal i.val j.val : ℝ) * x i * x j := by
  have hpsd := prs_m_psd x
  have hsplit : ∑ i : Fin 128, ∑ j : Fin 128, (mVal i.val j.val : ℝ) * x i * x j =
      4 * (∑ i : Fin 128, ∑ j : Fin 128, (aVal i.val j.val : ℝ) * x i * x j) +
      ∑ i : Fin 128, (d4Val i.val : ℝ) * x i ^ 2 := by
    have : ∀ i : Fin 128, ∑ j : Fin 128, (mVal i.val j.val : ℝ) * x i * x j =
        4 * (∑ j : Fin 128, (aVal i.val j.val : ℝ) * x i * x j) +
        (d4Val i.val : ℝ) * x i ^ 2 := by
      intro i
      simp only [mVal, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
      have hd : ∑ j : Fin 128, (((if i.val = j.val then d4Val i.val else 0 : Int) : ℝ) * x i * x j) =
          (d4Val i.val : ℝ) * x i ^ 2 := by
        rw [Finset.sum_eq_single i]
        · simp; ring
        · intro j _ hji; simp [Fin.ext_iff.not.mp hji.symm]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [← hd, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hd_nn : ∀ i : Fin 128, 0 ≤ (d4Val i.val : ℝ) := by
    have h : (List.range 128).all (fun i => 0 ≤ d4Val i) = true := by decide +kernel
    intro i
    exact_mod_cast of_decide_eq_true (List.all_eq_true.mp h i.val (List.mem_range.mpr i.isLt))
  have hd_le : ∑ i : Fin 128, (d4Val i.val : ℝ) * x i ^ 2 ≤ 5456 := by
    calc ∑ i : Fin 128, (d4Val i.val : ℝ) * x i ^ 2
        ≤ ∑ i : Fin 128, (d4Val i.val : ℝ) * 1 :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx i) (hd_nn i)
      _ = ∑ i : Fin 128, (d4Val i.val : ℝ) := by simp
      _ = 5456 := sum_d4Val
  linarith

end Erdos1186Cert
