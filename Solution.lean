module

public import Mathlib
public import Solution.UpperBound
public import Solution.LowerBound

@[expose] public section

open Filter Asymptotics

namespace Erdos1186

/--
`monoCount k n c` is the number of monochromatic $k$-term arithmetic progressions in
$\{1,\ldots,n\}$ under the $2$-colouring `c`. The progression $a, a+d, \ldots, a+(k-1)d$ with first
term $a$ and common difference $d \geq 1$ is the pair `(a, d)`, with $a \geq 1$ and
$a + (k-1)d \leq n$. Each progression is counted once.
-/
def monoCount (k n : ℕ) (c : ℕ → Bool) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ =>
    p.1 + (k - 1) * p.2 ≤ n ∧ ∀ i < k, c (p.1 + i * p.2) = c p.1).card

/--
`minMonoCount k n` is the least number of monochromatic $k$-term arithmetic progressions in a
$2$-colouring of $\{1,\ldots,n\}$. This is $A(n;k)$ in [Er80, p. 93]. The set of values contains
`monoCount k n (fun _ => true)`, so `sInf` is a true minimum.
-/
noncomputable def minMonoCount (k n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ c : ℕ → Bool, monoCount k n c = m}

/--
`δ k` is the largest constant $\delta_k$ such that every $2$-colouring of $\{1,\ldots,n\}$ has at
least $(\delta_k - o(1))n^2$ monochromatic $k$-term arithmetic progressions, that is,
$\liminf_{n\to\infty} A(n;k)/n^2$.
-/
noncomputable def δ (k : ℕ) : ℝ :=
  atTop.liminf (fun n : ℕ ↦ (minMonoCount k n : ℝ) / (n : ℝ) ^ 2)

private lemma monoCount_three_eq (n : ℕ) (c : ℕ → Bool) :
    monoCount 3 n c =
      ((Finset.Icc 1 n ×ˢ Finset.Icc 1 n).filter fun p : ℕ × ℕ =>
        p.1 + 2 * p.2 ≤ n ∧ c (p.1 + p.2) = c p.1 ∧ c (p.1 + 2 * p.2) = c p.1).card := by
  classical
  unfold monoCount
  congr 1
  ext p
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro _ _
  constructor
  · intro hall
    exact ⟨by simpa using hall 1 (by omega), by simpa using hall 2 (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi
    interval_cases i
    · simp
    · simpa using h1
    · simpa using h2

private lemma monoCount_three_mono {m n : ℕ} (hmn : m ≤ n) (c : ℕ → Bool) :
    monoCount 3 m c ≤ monoCount 3 n c := by
  rw [monoCount_three_eq, monoCount_three_eq]
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
  exact ⟨⟨⟨hp.1.1.1, hp.1.1.2.trans hmn⟩, ⟨hp.1.2.1, hp.1.2.2.trans hmn⟩⟩,
    hp.2.1.trans hmn, hp.2.2⟩

private lemma minMonoCount_three_le (n : ℕ) (c : ℕ → Bool) :
    minMonoCount 3 n ≤ monoCount 3 n c :=
  Nat.sInf_le ⟨c, rfl⟩

private lemma minMonoCount_three_le_sq (n : ℕ) :
    (minMonoCount 3 n : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
  have hle : minMonoCount 3 n ≤ n ^ 2 := by
    calc minMonoCount 3 n
        ≤ monoCount 3 n (fun _ => true) := minMonoCount_three_le n _
      _ ≤ (Finset.Icc 1 n ×ˢ Finset.Icc 1 n).card := by
          unfold monoCount; exact Finset.card_filter_le _ _
      _ = n ^ 2 := by rw [Finset.card_product, Nat.card_Icc]; simp [sq]
  have hR : (minMonoCount 3 n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hle
  by_cases hn : n = 0
  · subst hn; simp
  · have hpos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [div_le_one hpos]
    exact hR

private lemma prs_upper_bound : δ 3 ≤ 117 / 2192 := by
  unfold δ
  have h_ev : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, (minMonoCount 3 n : ℝ) / (n : ℝ) ^ 2 ≤ 117 / 2192 + ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max (200000 / ε) 1)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (by norm_num) (le_of_lt (lt_of_le_of_lt (le_max_right _ _) hN))
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hN_pos (by exact_mod_cast hn)
    have hn_ge_1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
      linarith [show (N : ℝ) ≤ (n : ℝ) by exact_mod_cast hn]
    have hmin_le : (minMonoCount 3 n : ℝ) ≤ 117 / 2192 * (n : ℝ) ^ 2 + 100000 * (n : ℝ) + 100000 := by
      calc (minMonoCount 3 n : ℝ)
          ≤ (monoCount 3 n (Erdos1186UB.cUB n) : ℝ) := by
            exact_mod_cast minMonoCount_three_le n (Erdos1186UB.cUB n)
        _ ≤ 117 / 2192 * (n : ℝ) ^ 2 + 100000 * (n : ℝ) + 100000 := by
            rw [monoCount_three_eq]
            exact Erdos1186UB.monoCount_cUB_le n
    have hdiv : (minMonoCount 3 n : ℝ) / (n : ℝ) ^ 2 ≤ 117 / 2192 + 200000 / (n : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : (117 / 2192 + 200000 / (n : ℝ)) * (n : ℝ) ^ 2 =
          117 / 2192 * (n : ℝ) ^ 2 + 200000 * (n : ℝ) := by field_simp
      rw [h1]
      nlinarith
    have htail : 200000 / (n : ℝ) ≤ ε := by
      rw [div_le_iff₀ hn_pos]
      have : 200000 / ε < (n : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN (by exact_mod_cast hn))
      have hmul := (div_lt_iff₀ hε).mp this
      linarith
    linarith
  have hle : ∀ ε : ℝ, 0 < ε →
      atTop.liminf (fun n : ℕ => (minMonoCount 3 n : ℝ) / (n : ℝ) ^ 2) ≤ 117 / 2192 + ε := by
    intro ε hε
    exact Filter.liminf_le_of_frequently_le (h_ev ε hε).frequently
      (isBoundedUnder_of ⟨0, fun n => by positivity⟩)
  exact le_of_forall_pos_le_add hle

private lemma prs_lower_bound : 1675 / 32768 ≤ δ 3 := by
  unfold δ
  have h_bdd_above : IsBoundedUnder (· ≤ ·) atTop
      (fun n : ℕ => (minMonoCount 3 n : ℝ) / (n : ℝ) ^ 2) :=
    isBoundedUnder_of ⟨1, minMonoCount_three_le_sq⟩
  have h_ev : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, 1675 / 32768 - ε ≤ (minMonoCount 3 n : ℝ) / (n : ℝ) ^ 2 := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max (256 / ε) 256)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn_gt_256 : (256 : ℝ) < (n : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN (by exact_mod_cast hn))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    set q : ℕ := 2 * (n / 256)
    have hq_even : q % 2 = 0 := by omega
    have hn'_le : 128 * q ≤ n := by omega
    have hn'_gt : (n : ℝ) - 256 ≤ ((128 * q : ℕ) : ℝ) := by
      have : n ≤ 128 * q + 256 := by omega
      have : (n : ℝ) ≤ ((128 * q : ℕ) : ℝ) + 256 := by exact_mod_cast this
      linarith
    have hmin_ge : (1675 / 32768 : ℝ) * ((128 * q : ℕ) : ℝ) ^ 2 - ((128 * q : ℕ) : ℝ) ≤
        (minMonoCount 3 n : ℝ) := by
      have hcard : ∀ c : ℕ → Bool,
          (1675 / 32768 : ℝ) * ((128 * q : ℕ) : ℝ) ^ 2 - ((128 * q : ℕ) : ℝ) ≤
            (monoCount 3 n c : ℝ) := by
        intro c
        calc (1675 / 32768 : ℝ) * ((128 * q : ℕ) : ℝ) ^ 2 - ((128 * q : ℕ) : ℝ)
            ≤ (monoCount 3 (128 * q) c : ℝ) := by
              rw [monoCount_three_eq]
              exact Erdos1186LB.monoCount_lower_even q hq_even c
          _ ≤ (monoCount 3 n c : ℝ) := by
              exact_mod_cast monoCount_three_mono hn'_le c
      obtain ⟨c, hc⟩ := Nat.sInf_mem (⟨monoCount 3 n (fun _ => true), ⟨fun _ => true, rfl⟩⟩ :
        {m : ℕ | ∃ c : ℕ → Bool, monoCount 3 n c = m}.Nonempty)
      rw [show minMonoCount 3 n = monoCount 3 n c from hc.symm]
      exact hcard c
    have hn'_nn : 0 ≤ (n : ℝ) - 256 := by linarith
    have hn'_leR : ((128 * q : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn'_le
    have hsq : ((n : ℝ) - 256) ^ 2 ≤ ((128 * q : ℕ) : ℝ) ^ 2 := by nlinarith
    have hpoly : (1675 / 32768 : ℝ) * (n : ℝ) ^ 2 - 256 * (n : ℝ) ≤
        (minMonoCount 3 n : ℝ) := by nlinarith
    have hdiv : 1675 / 32768 - 256 / (n : ℝ) ≤ (minMonoCount 3 n : ℝ) / (n : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : (1675 / 32768 - 256 / (n : ℝ)) * (n : ℝ) ^ 2 =
          1675 / 32768 * (n : ℝ) ^ 2 - 256 * (n : ℝ) := by field_simp
      rw [h1]; exact hpoly
    have htail : 256 / (n : ℝ) ≤ ε := by
      rw [div_le_iff₀ hn_pos]
      have : 256 / ε < (n : ℝ) :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN (by exact_mod_cast hn))
      have hmul := (div_lt_iff₀ hε).mp this
      linarith
    linarith
  have h_cobdd : IsCoboundedUnder (· ≥ ·) atTop
      (fun n : ℕ => (minMonoCount 3 n : ℝ) / (n : ℝ) ^ 2) :=
    isCoboundedUnder_ge_of_le atTop minMonoCount_three_le_sq
  have hge : ∀ ε : ℝ, 0 < ε →
      1675 / 32768 - ε ≤ atTop.liminf (fun n : ℕ => (minMonoCount 3 n : ℝ) / (n : ℝ) ^ 2) := by
    intro ε hε
    exact Filter.le_liminf_of_le h_cobdd (h_ev ε hε)
  exact le_of_forall_pos_le_add fun ε hε => by linarith [hge ε hε]

/--
Parrilo, Robertson, and Saracino [PRS08] have proved
$$0.0511\approx \frac{1675}{32768}\leq \delta_3 \leq \frac{117}{2192}\approx 0.0533,$$
and conjectured the upper bound is correct.
-/
theorem erdos_1186.variants.prs_bounds : 1675 / 32768 ≤ δ 3 ∧ δ 3 ≤ 117 / 2192 :=
  ⟨prs_lower_bound, prs_upper_bound⟩

end Erdos1186
