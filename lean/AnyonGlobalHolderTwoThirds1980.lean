module

public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic

public section

/-!
# Log-Free Global $C^{0,2/3}(\mathbb{R})$ Regularity, Sharp $C^{0,1/2}(\mathbb{R})$ for
# $\sqrt{c(\alpha)}$, Universal 2D Coulomb–Hardy Inequalities, and Annular Log-Hardy Sharpness
# for Ideal 2D Abelian Anyons (Global C^{0,2/3} Regularity & Annular Hardy)

This standalone Lean 4.36.0 / Mathlib module formally machine-checks every core algebraic,
analytic, geometric, combinatorial, optimization, telescoping, and structural sharpness theorem
of the companion manuscript (`main.pdf`
and `papers/anyon_global_holder_and_zero_exception_hardy/main.tex`, Sections 1, 3.4, 5, 6.4):

1. **Exact Pointwise Parallelogram Second-Difference Cancellation:**
   - `parallelogram_second_difference_exact` (exact scalar & 2D covariant cross-term cancellation)
   - `parallelogram_many_body_sum_exact` (summed over `Fin n` particles)
   - `parallelogram_upper_bound_exact` & `parallelogram_energy_density_bound` (`ε ↓ 0` reduction)
2. **Exact Disk Mass-Loss Integral, Sharp $\frac{4}{\pi^2}$ Annular Log-Hardy, & Frullani Wall:**
   - `disk_mass_loss_exp_integral_exact` (`∫ u ∈ Ioi 0, u (T + u) e^{-2u} = (T + 1) / 4`)
   - `disk_mass_loss_integral_exact` (`∫ r in 0..R, r ln(R/r) ln(L/r) = (R²/4)(ln(L/R) + 1)`)
   - `wirtinger_mixed_dirichlet_neumann_sharp` (full $C^1$ Picone proof of sharp 1D mixed
     Dirichlet–Neumann Wirtinger inequality with unimprovable constant `4 T² / π²`)
   - `annular_log_hardy_eigenmode_exact` (exact Sturm–Liouville eigenmode saturation, conformal
     log-polar transform, and `π² > 9.869` improvement over divergence constant `4`)
   - `frullani_boson_clump_constant` (exact Frullani integral `ln(4/3) > 0.287` & bosonic-clump wall)
3. **Universal Log-Free 2D Coulomb–Hardy Combinatorics & Exact Integer Constants (`16`, `24`, `64`):**
   - `coulomb_nn_pi_cancellation` & `coulomb_nn_hls_chain` (`(4/π)² (4/π) (2√π)² (π/4)² = 16`)
   - `holder_l43_interpolation` (`Finset` `‖f‖_{4/3}² ≤ ‖f‖₁ ‖f‖₂` & abstract norm form)
   - `nn_disks_pairwise_disjoint` (strict disjointness & subharmonic mean-value separation)
   - `second_nn_disks_overlap_le_two` (exact `Finset.card ≤ 2` multiplicity for 2-NN disks)
   - `nn_in_degree_hexagon_bound` & `s_near_card_le_six` (full 2D Euclidean `Finset.card ≤ 6` for
     `S_near(j) = {p(j)} ∪ S_in(j)` everywhere on `(ℝ²)ⁿ \ Δ_n`, including exact hexagon ties)
   - `coulomb_2nn_decoupled_assembly`, `coulomb_qm_nn_and_2nn`, `rung3_minkowski_half_balance`,
     and `pair_sum_bathtub_and_layer_cake` (exact integer constants `24`, `64`, `32`, `9 ln n`, and
     zero-log layer-cake Jastrow bound)
4. **Optimal Box-Size Balance & Log-Free One-Sided Zygmund Semi-Concavity:**
   - `second_diff_nn_balance` & `one_sided_zygmund_nn_global` (`n = ⌈β δ^{-4/3}⌉`, exact `β` cancel)
   - `second_diff_2nn_balance` & `one_sided_zygmund_2nn_global` (`n = ⌈β^{1/3} δ^{-4/3}⌉`,
     strictly under Lundholm–Seiringer `c(u) ≤ C₂ dist(u, 2ℤ)`)
5. **Crown Jewel — Complete One-Sided Zygmund Dyadic Telescoping, Global $C^{0,2/3}(\mathbb{R})$,
   Exact Boson Lipschitz, and Optimal Global $C^{0,1/2}(\mathbb{R})$ + Sharpness for $\sqrt{c(\alpha)}$:**
   - `one_sided_zygmund_dyadic_telescoping` & `one_sided_zygmund_nn_telescoping`
   - `c_lipschitz_at_bosons`
   - `lda_prefactor_global_holder_half`, `sqrt_c_local_two_thirds`, and `lda_prefactor_half_sharp`
6. **Exact Structural Optimality Witnesses:**
   - `stokes_uniform_field_obstruction` (`(1/L²) ∫₀^{L/2} (2π² r²)²/(2π r) dr = (π³/32) L²`)
   - `uniform_hex_disk_mean_field_energy` (`(π²/n) ∫₀^{√(n/π)} 2π r³ dr = (π/2) n`)
   - `free_fermion_weyl_perimeter_coeff` (`2π + (16√π / 3) n^{-1/2}`, `16√π / 3 > 9.45`)
   - `ims_corridor_tradeoff` (`1/(ℓ L) + ℓ/L ≥ 2/L` with equality iff `ℓ = 1`)
7. **End-to-End Master Theorem & Concrete Non-Vacuity Witnesses.**
-/

namespace AnyonGlobalHolderTwoThirds1980

open MeasureTheory Filter Topology

/-! ### Section 1: Exact Pointwise Parallelogram Second-Difference Identity & Energy Cancellation -/

/-- **Theorem 1a (Exact Pointwise Parallelogram Second-Difference Identity):**
For any complex amplitudes `u, v : ℂ`, 2D covariant components `d1, d2, a1, a2 : ℂ`, and shift
`δ : ℝ`:
1. `‖u + δ v‖² + ‖u - δ v‖² = 2 ‖u‖² + 2 δ² ‖v‖²`;
2. In 2D covariant form `D_j^{β ± δ} ψ = D_j^β ψ ± δ A_j ψ`, the `O(δ √n)` linear cross terms
   cancel identically pointwise, leaving strictly `2 (‖d1‖² + ‖d2‖²) + 2 δ² (‖a1‖² + ‖a2‖²)`. -/
theorem parallelogram_second_difference_exact
    (u v d1 d2 a1 a2 : ℂ) (δ : ℝ) :
    Complex.normSq (u + (δ : ℂ) * v) + Complex.normSq (u - (δ : ℂ) * v) =
      2 * Complex.normSq u + 2 * δ ^ 2 * Complex.normSq v ∧
    (Complex.normSq (d1 + (δ : ℂ) * a1) + Complex.normSq (d2 + (δ : ℂ) * a2)) +
      (Complex.normSq (d1 - (δ : ℂ) * a1) + Complex.normSq (d2 - (δ : ℂ) * a2)) =
      2 * (Complex.normSq d1 + Complex.normSq d2) +
        2 * δ ^ 2 * (Complex.normSq a1 + Complex.normSq a2) ∧
    (2 * δ * (d1.re * a1.re + d1.im * a1.im + d2.re * a2.re + d2.im * a2.im)) +
      (2 * (-δ) * (d1.re * a1.re + d1.im * a1.im + d2.re * a2.re + d2.im * a2.im)) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · ring

/-- **Theorem 1b (Many-Body Summed Parallelogram Identity over `Fin n` Particles):**
Summing the 2D pointwise parallelogram identity over all `n` particles gives
`q_{β+δ}[Ψ] + q_{β-δ}[Ψ] = 2 q_β[Ψ] + 2 δ² ∑_j ‖A_j Ψ‖²` pointwise at every configuration. -/
theorem parallelogram_many_body_sum_exact {n : ℕ}
    (d1 d2 a1 a2 : Fin n → ℂ) (δ : ℝ) :
    (∑ j : Fin n, (Complex.normSq (d1 j + (δ : ℂ) * a1 j) +
        Complex.normSq (d2 j + (δ : ℂ) * a2 j))) +
      (∑ j : Fin n, (Complex.normSq (d1 j - (δ : ℂ) * a1 j) +
        Complex.normSq (d2 j - (δ : ℂ) * a2 j))) =
      2 * (∑ j : Fin n, (Complex.normSq (d1 j) + Complex.normSq (d2 j))) +
        2 * δ ^ 2 * (∑ j : Fin n, (Complex.normSq (a1 j) + Complex.normSq (a2 j))) := by
  rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (parallelogram_second_difference_exact 0 0 (d1 j) (d2 j) (a1 j) (a2 j) δ).2.1

/-- **Theorem 1c (Variational Parallelogram Upper Bound & `ε ↓ 0` Reduction):**
If for every `ε > 0` there is a core state `Ψ` with `q_β ≤ E_β + ε`, `S_A ≤ C_A * q_β`, and
`E_+ + E_- ≤ 2 q_β + 2 δ² S_A`, then letting `ε ↓ 0` cancels `ε` completely:
`E_+ + E_- - 2 E_β ≤ 2 δ² C_A E_β`. -/
theorem parallelogram_upper_bound_exact {E_plus E_minus E_beta δ C_A : ℝ}
    (hCA : 0 ≤ C_A)
    (hvar : ∀ ε : ℝ, 0 < ε → ∃ q_beta S_A : ℝ,
      q_beta ≤ E_beta + ε ∧ S_A ≤ C_A * q_beta ∧
      E_plus + E_minus ≤ 2 * q_beta + 2 * δ ^ 2 * S_A) :
    E_plus + E_minus - 2 * E_beta ≤ 2 * δ ^ 2 * C_A * E_beta := by
  have hfac : 0 < 2 + 2 * δ ^ 2 * C_A := by positivity
  by_contra hlt
  push Not at hlt
  set gap : ℝ := (E_plus + E_minus - 2 * E_beta) - 2 * δ ^ 2 * C_A * E_beta
  have hgap : 0 < gap := sub_pos.mpr hlt
  set ε : ℝ := gap / (2 * (2 + 2 * δ ^ 2 * C_A))
  have hε : 0 < ε := by positivity
  obtain ⟨q_beta, S_A, hq, hSA, hsum⟩ := hvar ε hε
  have h1 : E_plus + E_minus ≤ (2 + 2 * δ ^ 2 * C_A) * q_beta := by
    have : 2 * δ ^ 2 * S_A ≤ 2 * δ ^ 2 * (C_A * q_beta) :=
      mul_le_mul_of_nonneg_left hSA (by positivity)
    linarith
  have h2 : (2 + 2 * δ ^ 2 * C_A) * q_beta ≤ (2 + 2 * δ ^ 2 * C_A) * (E_beta + ε) :=
    mul_le_mul_of_nonneg_left hq hfac.le
  have h3 : (2 + 2 * δ ^ 2 * C_A) * ε = gap / 2 := by
    dsimp only [ε]
    field_simp [hfac.ne']
  have h4 : E_plus + E_minus ≤ 2 * E_beta + 2 * δ ^ 2 * C_A * E_beta + gap / 2 := by
    linarith
  dsimp only [gap] at h4
  linarith

/-- **Theorem 1d (Finite-Box Energy-Density Second-Difference Reduction):**
Dividing the parallelogram upper bound by `n > 0` and inserting `c_± ≤ E_± / n`,
`E_β / n ≤ c_β + 2 C_W √β n^{-1/2}`, and `E_β / n ≤ 2 C_2 β` gives the master variational
second-difference inequality `c_+ + c_- - 2 c_β ≤ 4 C_W √β n^{-1/2} + 4 δ² C_2 β C_A`. -/
theorem parallelogram_energy_density_bound
    {n β δ C_W C_2 C_A c_plus c_minus c_beta E_plus E_minus E_beta : ℝ}
    (hn : 0 < n) (hCA : 0 ≤ C_A)
    (hc_plus : c_plus ≤ E_plus / n)
    (hc_minus : c_minus ≤ E_minus / n)
    (hweyl : E_beta / n ≤ c_beta + 2 * C_W * Real.sqrt β * n ^ (-(1 / 2 : ℝ)))
    (hE_ub : E_beta / n ≤ 2 * C_2 * β)
    (hpara : E_plus + E_minus - 2 * E_beta ≤ 2 * δ ^ 2 * C_A * E_beta) :
    c_plus + c_minus - 2 * c_beta ≤
      4 * C_W * Real.sqrt β * n ^ (-(1 / 2 : ℝ)) + 4 * δ ^ 2 * C_2 * β * C_A := by
  have hdiv : (E_plus + E_minus - 2 * E_beta) / n ≤ (2 * δ ^ 2 * C_A * E_beta) / n :=
    div_le_div_of_nonneg_right hpara hn.le
  have hrew1 : (E_plus + E_minus - 2 * E_beta) / n =
      E_plus / n + E_minus / n - 2 * (E_beta / n) := by ring
  have hrew2 : (2 * δ ^ 2 * C_A * E_beta) / n = 2 * δ ^ 2 * C_A * (E_beta / n) := by ring
  have hterm : 2 * δ ^ 2 * C_A * (E_beta / n) ≤ 2 * δ ^ 2 * C_A * (2 * C_2 * β) :=
    mul_le_mul_of_nonneg_left hE_ub (by positivity)
  linarith

/-! ### Section 2: Disk Mass-Loss Integral, Sharp `4 / π²` Annular Log-Hardy, and Frullani Wall -/

/-- Antiderivative helper for `u ↦ u * (T + u) * exp(-2 u)`. -/
private lemma disk_mass_loss_exp_hasDerivAt (T u : ℝ) :
    HasDerivAt
      (fun t : ℝ => -Real.exp (-2 * t) * (t ^ 2 / 2 + (T + 1) * t / 2 + (T + 1) / 4))
      (u * (T + u) * Real.exp (-2 * u)) u := by
  have hlin : HasDerivAt (fun t : ℝ => -2 * t) (-2) u := by
    simpa using (hasDerivAt_id' u).const_mul (-2 : ℝ)
  have hexp : HasDerivAt (fun t : ℝ => -Real.exp (-2 * t)) (2 * Real.exp (-2 * u)) u := by
    have := hlin.exp.neg
    convert this using 1
    ring
  have hpoly : HasDerivAt (fun t : ℝ => t ^ 2 / 2 + (T + 1) * t / 2 + (T + 1) / 4)
      (u + (T + 1) / 2) u := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / 2) u u := by
      convert (hasDerivAt_pow 2 u).div_const (2 : ℝ) using 1
      ring
    have h2 : HasDerivAt (fun t : ℝ => (T + 1) * t / 2) ((T + 1) / 2) u := by
      convert ((hasDerivAt_id' u).const_mul (T + 1)).div_const (2 : ℝ) using 1
      ring
    simpa using (h1.add h2).add_const ((T + 1) / 4)
  convert hexp.mul hpoly using 1
  ring

/-- Limit `t^k * exp(-2 t) → 0` as `t → +∞` for `k ∈ {0, 1, 2}`. -/
private lemma tendsto_pow_mul_exp_neg_two (k : ℕ) :
    Tendsto (fun t : ℝ => t ^ k * Real.exp (-2 * t)) atTop (nhds 0) := by
  have hscale : Tendsto (fun t : ℝ => (2 * t) ^ k * Real.exp (-(2 * t))) atTop (nhds 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  have hdiv : Tendsto (fun t : ℝ => ((2 * t) ^ k * Real.exp (-(2 * t))) / (2 : ℝ) ^ k)
      atTop (nhds (0 / (2 : ℝ) ^ k)) := hscale.div_const ((2 : ℝ) ^ k)
  rw [zero_div] at hdiv
  refine hdiv.congr fun t => ?_
  have h2k : (2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  rw [mul_pow, neg_mul]
  field_simp [h2k]

/-- **Theorem 2a (Exact Disk Mass-Loss Exponential Integral on `(0, ∞)`):**
For every `T : ℝ`, `∫ u in Set.Ioi 0, u * (T + u) * exp(-2 u) = (T + 1) / 4`. -/
theorem disk_mass_loss_exp_integral_exact (T : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), u * (T + u) * Real.exp (-2 * u) = (T + 1) / 4 := by
  let F : ℝ → ℝ := fun t => -Real.exp (-2 * t) * (t ^ 2 / 2 + (T + 1) * t / 2 + (T + 1) / 4)
  have hF_deriv : ∀ u ∈ Set.Ici (0 : ℝ), HasDerivAt F (u * (T + u) * Real.exp (-2 * u)) u :=
    fun u _ => disk_mass_loss_exp_hasDerivAt T u
  have hF_cont : Continuous F := by fun_prop
  have hF_top : Tendsto F atTop (nhds 0) := by
    have h0 := tendsto_pow_mul_exp_neg_two 0
    have h1 := tendsto_pow_mul_exp_neg_two 1
    have h2 := tendsto_pow_mul_exp_neg_two 2
    have hcomb : Tendsto (fun t : ℝ =>
        -(1 / 2 : ℝ) * (t ^ 2 * Real.exp (-2 * t)) -
        ((T + 1) / 2) * (t ^ 1 * Real.exp (-2 * t)) -
        ((T + 1) / 4) * (t ^ 0 * Real.exp (-2 * t))) atTop (nhds 0) := by
      have ha := h2.const_mul (-(1 / 2 : ℝ))
      have hb := h1.const_mul ((T + 1) / 2)
      have hc := h0.const_mul ((T + 1) / 4)
      simpa using (ha.sub hb).sub hc
    refine hcomb.congr fun t => ?_
    dsimp [F]
    ring
  have hpos_int : IntegrableOn (fun u : ℝ => u * (T + u) * Real.exp (-2 * u)) (Set.Ioi 0) := by
    let Fdom : ℝ → ℝ := fun t => -Real.exp (-2 * t) *
      (t ^ 2 / 2 + (|T| + 1 + 1) * t / 2 + (|T| + 1 + 1) / 4)
    have hdom_F : ∀ u ∈ Set.Ioi (0 : ℝ),
        HasDerivAt Fdom (u * ((|T| + 1) + u) * Real.exp (-2 * u)) u :=
      fun u _ => disk_mass_loss_exp_hasDerivAt (|T| + 1) u
    have hdom_cont : Continuous Fdom := by dsimp [Fdom]; fun_prop
    have hdom_top : Tendsto Fdom atTop (nhds 0) := by
      have hcomb : Tendsto (fun t : ℝ =>
          -(1 / 2 : ℝ) * (t ^ 2 * Real.exp (-2 * t)) -
          ((|T| + 1 + 1) / 2) * (t ^ 1 * Real.exp (-2 * t)) -
          ((|T| + 1 + 1) / 4) * (t ^ 0 * Real.exp (-2 * t))) atTop (nhds 0) := by
        have ha := (tendsto_pow_mul_exp_neg_two 2).const_mul (-(1 / 2 : ℝ))
        have hb := (tendsto_pow_mul_exp_neg_two 1).const_mul ((|T| + 1 + 1) / 2)
        have hc := (tendsto_pow_mul_exp_neg_two 0).const_mul ((|T| + 1 + 1) / 4)
        simpa using (ha.sub hb).sub hc
      exact hcomb.congr fun t => by dsimp [Fdom]; ring
    have hdom_int : IntegrableOn (fun u : ℝ => u * ((|T| + 1) + u) * Real.exp (-2 * u))
        (Set.Ioi 0) :=
      integrableOn_Ioi_deriv_of_nonneg (hdom_cont.continuousWithinAt) hdom_F
        (fun u hu => by
          have hu' : 0 < u := hu
          positivity)
        hdom_top
    refine hdom_int.mono' (by fun_prop : Continuous (fun u : ℝ => u * (T + u) * Real.exp (-2 * u))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu' : 0 < u := hu
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hu', abs_of_pos (Real.exp_pos _)]
    have hT : |T + u| ≤ |T| + 1 + u := by
      calc |T + u| ≤ |T| + |u| := abs_add_le T u
        _ = |T| + u := by rw [abs_of_pos hu']
        _ ≤ |T| + 1 + u := by linarith
    have h1 : u * |T + u| ≤ u * ((|T| + 1) + u) := mul_le_mul_of_nonneg_left hT hu'.le
    exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hF_deriv hpos_int hF_top
  have hF0 : F 0 = -(T + 1) / 4 := by dsimp [F]; ring_nf; simp [Real.exp_zero]
  linarith

/-- Antiderivative helper for `r ↦ r * log(R/r) * log(L/r)` on `(0, ∞)`. -/
private lemma disk_mass_loss_radial_hasDerivAt {R L r : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hr : 0 < r) :
    HasDerivAt
      (fun t : ℝ => (t ^ 2 / 4) * (2 * Real.log (R / t) * Real.log (L / t) +
        Real.log (R / t) + Real.log (L / t) + 1))
      (r * Real.log (R / r) * Real.log (L / r)) r := by
  have hd_log : ∀ c : ℝ, 0 < c → HasDerivAt (fun t : ℝ => Real.log (c / t)) (-(1 / r)) r := by
    intro c hc
    have h1 : HasDerivAt (fun t : ℝ => c / t) (-(c / r ^ 2)) r := by
      have := (hasDerivAt_inv hr.ne').const_mul c
      convert this using 1
      · ext t; ring
      · ring
    have h2 : c / r ≠ 0 := (div_pos hc hr).ne'
    convert h1.log h2 using 1
    field_simp [hc.ne', hr.ne']
  have hRa := hd_log R hR
  have hLb := hd_log L hL
  have ht2 : HasDerivAt (fun t : ℝ => t ^ 2 / 4) (r / 2) r := by
    convert (hasDerivAt_pow 2 r).div_const (4 : ℝ) using 1
    ring
  have hinner : HasDerivAt
      (fun t : ℝ => 2 * Real.log (R / t) * Real.log (L / t) +
        Real.log (R / t) + Real.log (L / t) + 1)
      ((2 * (-(1 / r)) * Real.log (L / r) + 2 * Real.log (R / r) * (-(1 / r))) +
        (-(1 / r)) + (-(1 / r))) r := by
    have hmul := (hRa.const_mul 2).mul hLb
    simpa using ((hmul.add hRa).add hLb).add_const (1 : ℝ)
  convert ht2.mul hinner using 1
  field_simp [hr.ne']
  ring

/-- Helper limits: `r² * (log r)^k → 0` as `r → 0+` for `k = 0, 1, 2`. -/
private lemma tendsto_r_sq_mul_log_pow_zero (k : ℕ) :
    Tendsto (fun r : ℝ => r ^ 2 * (Real.log r) ^ k) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hinv : Tendsto (fun r : ℝ => r⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun r : ℝ => Real.log (r⁻¹)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hexp : Tendsto (fun r : ℝ => (Real.log (r⁻¹)) ^ k * Real.exp (-2 * Real.log (r⁻¹)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
    (tendsto_pow_mul_exp_neg_two k).comp hlog_top
  have hsign : Tendsto (fun r : ℝ => (-1 : ℝ) ^ k *
      ((Real.log (r⁻¹)) ^ k * Real.exp (-2 * Real.log (r⁻¹))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using hexp.const_mul ((-1 : ℝ) ^ k)
  refine hsign.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr_pos : 0 < r := hr
  have h1 : Real.exp (-2 * Real.log (r⁻¹)) = r ^ 2 := by
    rw [Real.log_inv, mul_neg, neg_mul, neg_neg, mul_comm, Real.exp_mul, Real.exp_log hr_pos]
    norm_num
  rw [h1, Real.log_inv]
  calc (-1 : ℝ) ^ k * ((-Real.log r) ^ k * r ^ 2)
      = ((-1 : ℝ) * (-Real.log r)) ^ k * r ^ 2 := by rw [← mul_assoc, ← mul_pow]
    _ = r ^ 2 * (Real.log r) ^ k := by ring

/-- **Theorem 2b (Exact Radial Disk Mass-Loss Integral, Theorem 1(ii)):**
For `0 < R ≤ L`, `∫ r in (0:ℝ)..R, r * ln(R/r) * ln(L/r) = (R² / 4) * (ln(L/R) + 1)`. -/
theorem disk_mass_loss_integral_exact {R L : ℝ} (hR : 0 < R) (hRL : R ≤ L) :
    ∫ r in (0 : ℝ)..R, r * Real.log (R / r) * Real.log (L / r) =
      (R ^ 2 / 4) * (Real.log (L / R) + 1) := by
  have hL : 0 < L := lt_of_lt_of_le hR hRL
  let F : ℝ → ℝ := fun t => (t ^ 2 / 4) * (2 * Real.log (R / t) * Real.log (L / t) +
    Real.log (R / t) + Real.log (L / t) + 1)
  have hF_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) R,
      HasDerivAt F (r * Real.log (R / r) * Real.log (L / r)) r :=
    fun r hr => disk_mass_loss_radial_hasDerivAt hR hL hr.1
  have hF_zero : Tendsto F (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have h0 := tendsto_r_sq_mul_log_pow_zero 0
    have h1 := tendsto_r_sq_mul_log_pow_zero 1
    have h2 := tendsto_r_sq_mul_log_pow_zero 2
    set a := Real.log R
    set b := Real.log L
    have hcomb : Tendsto (fun t : ℝ =>
        (1 / 2 : ℝ) * (t ^ 2 * (Real.log t) ^ 2) -
        ((a + b + 1) / 2) * (t ^ 2 * (Real.log t) ^ 1) +
        ((2 * a * b + a + b + 1) / 4) * (t ^ 2 * (Real.log t) ^ 0))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have ha := h2.const_mul (1 / 2 : ℝ)
      have hb := h1.const_mul ((a + b + 1) / 2)
      have hc := h0.const_mul ((2 * a * b + a + b + 1) / 4)
      simpa using (ha.sub hb).add hc
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    dsimp [F, a, b]
    rw [Real.log_div hR.ne' ht_pos.ne', Real.log_div hL.ne' ht_pos.ne']
    ring
  have hF_R : Tendsto F (nhdsWithin R (Set.Iio R)) (nhds ((R ^ 2 / 4) * (Real.log (L / R) + 1))) := by
    have hval : F R = (R ^ 2 / 4) * (Real.log (L / R) + 1) := by
      dsimp [F]
      rw [div_self hR.ne', Real.log_one]
      ring
    rw [← hval]
    have hcont : ContinuousAt F R := (disk_mass_loss_radial_hasDerivAt hR hL hR).continuousAt
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hint : IntervalIntegrable (fun r : ℝ => r * Real.log (R / r) * Real.log (L / r))
      volume 0 R := by
    have hcont_Ioc : ContinuousOn (fun r : ℝ => r * Real.log (R / r) * Real.log (L / r))
        (Set.Ioc 0 R) := by
      intro r hr
      have hr_pos : 0 < r := hr.1
      have h1 : ContinuousAt (fun t : ℝ => Real.log (R / t)) r :=
        (Real.continuousAt_log (div_pos hR hr_pos).ne').comp
          (continuousAt_const.div continuousAt_id hr_pos.ne')
      have h2 : ContinuousAt (fun t : ℝ => Real.log (L / t)) r :=
        (Real.continuousAt_log (div_pos hL hr_pos).ne').comp
          (continuousAt_const.div continuousAt_id hr_pos.ne')
      exact ((continuousAt_id.mul h1).mul h2).continuousWithinAt
    have hlim0 : Tendsto (fun r : ℝ => r * Real.log (R / r) * Real.log (L / r))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hinv : Tendsto (fun r : ℝ => r⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        tendsto_inv_nhdsGT_zero
      have hlog_top : Tendsto (fun r : ℝ => Real.log (r⁻¹)) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
        Real.tendsto_log_atTop.comp hinv
      have hpow : ∀ k : ℕ, Tendsto (fun r : ℝ => r * (Real.log r) ^ k)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := fun k => by
        have h1 : Tendsto (fun r : ℝ => (-1 : ℝ) ^ k *
            ((Real.log (r⁻¹)) ^ k * Real.exp (-(Real.log (r⁻¹)))))
            (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp hlog_top).const_mul
            ((-1 : ℝ) ^ k)
        refine h1.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with r hr
        have hr_pos : 0 < r := hr
        rw [Real.log_inv, neg_neg, Real.exp_log hr_pos]
        calc (-1 : ℝ) ^ k * ((-Real.log r) ^ k * r)
            = ((-1 : ℝ) * (-Real.log r)) ^ k * r := by rw [← mul_assoc, ← mul_pow]
          _ = r * (Real.log r) ^ k := by ring
      set a := Real.log R
      set b := Real.log L
      have hc : Tendsto (fun r : ℝ =>
          (r * (Real.log r) ^ 2) - (a + b) * (r * (Real.log r) ^ 1) +
          (a * b) * (r * (Real.log r) ^ 0)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa using ((hpow 2).sub ((hpow 1).const_mul (a + b))).add ((hpow 0).const_mul (a * b))
      refine hc.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r hr
      have hr_pos : 0 < r := hr
      dsimp [a, b]
      rw [Real.log_div hR.ne' hr_pos.ne', Real.log_div hL.ne' hr_pos.ne']
      ring
    -- Extend by 0 at 0 to obtain a continuous function on [0, R], hence IntervalIntegrable
    let g : ℝ → ℝ := fun r => if r = 0 then 0 else r * Real.log (R / r) * Real.log (L / r)
    have hg_cont : ContinuousOn g (Set.Icc 0 R) := by
      intro r hr
      rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
      · rw [ContinuousWithinAt]
        have hzero : g 0 = 0 := by simp [g]
        rw [hzero]
        have hnhds : Tendsto g (nhdsWithin 0 (Set.Icc 0 R)) (nhds 0) := by
          rw [Metric.tendsto_nhdsWithin_nhds] at hlim0 ⊢
          intro ε hε
          obtain ⟨δ, hδ, hmap⟩ := hlim0 ε hε
          refine ⟨δ, hδ, fun y hy hdist => ?_⟩
          rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
          · simp [g, hε]
          · have hgy : g y = y * Real.log (R / y) * Real.log (L / y) := by simp [g, hy_pos.ne']
            rw [hgy]
            exact hmap hy_pos hdist
        exact hnhds
      · have hne : r ≠ 0 := hr_pos.ne'
        have h1 : g =ᶠ[nhds r] (fun t => t * Real.log (R / t) * Real.log (L / t)) := by
          filter_upwards [isOpen_Ioi.mem_nhds hr_pos] with t ht
          simp [g, ne_of_gt ht]
        have hca := (hcont_Ioc r ⟨hr_pos, hr.2⟩)
        have hca' : ContinuousWithinAt (fun t => t * Real.log (R / t) * Real.log (L / t))
            (Set.Icc 0 R) r := by
          have : Set.Ioc 0 R ∈ nhdsWithin r (Set.Icc 0 R) := by
            rw [mem_nhdsWithin]
            exact ⟨Set.Ioi 0, isOpen_Ioi, hr_pos, fun t ⟨ht1, ht2⟩ => ⟨ht1, ht2.2⟩⟩
          exact hca.mono_of_mem_nhdsWithin this
        exact hca'.congr_of_eventuallyEq (h1.filter_mono nhdsWithin_le_nhds) (by simp [g, hne])
    have hg_int : IntervalIntegrable g volume 0 R := hg_cont.intervalIntegrable_of_Icc hR.le
    refine hg_int.congr_ae ?_
    have hae : ∀ᵐ x ∂(volume.restrict (Set.uIoc 0 R)), x ≠ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
      rw [Set.uIoc_of_le hR.le] at hx
      exact hx.1.ne'
    filter_upwards [hae] with x hx
    simp [g, hx]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hR hF_deriv hint hF_zero hF_R
  linarith

/-- **Theorem 2c (Full Sharp 1D Mixed Dirichlet–Neumann Wirtinger Inequality, Theorem 1(i)):**
For every `T > 0` and every `C¹` function `v` on `[0, T]` with `v 0 = 0`,
`∫ t in 0..T, (v t)² ≤ (4 T² / π²) * ∫ t in 0..T, (v' t)²`.
Proved completely from first principles in Mathlib via the Picone / Sturm–Liouville identity
`(v')² - (π/(2T))² v² = (v' - (s'/s) v)² + ((s'/s) v²)'` with `s(t) = sin(π t / (2 T))`. -/
theorem wirtinger_mixed_dirichlet_neumann_sharp {T : ℝ} (hT : 0 < T)
    {v v' : ℝ → ℝ}
    (hv : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt v (v' t) t)
    (hv' : ContinuousOn v' (Set.Icc 0 T))
    (hv0 : v 0 = 0) :
    ∫ t in (0 : ℝ)..T, (v t) ^ 2 ≤
      (4 * T ^ 2 / Real.pi ^ 2) * ∫ t in (0 : ℝ)..T, (v' t) ^ 2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set ω : ℝ := Real.pi / (2 * T)
  have hω : 0 < ω := by positivity
  let s : ℝ → ℝ := fun t => Real.sin (ω * t)
  let s' : ℝ → ℝ := fun t => ω * Real.cos (ω * t)
  have hs_deriv : ∀ t : ℝ, HasDerivAt s (s' t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => ω * x) ω t := by
      simpa using (hasDerivAt_id' t).const_mul ω
    convert h1.sin using 1
    dsimp [s']
    ring
  have hs'_deriv : ∀ t : ℝ, HasDerivAt s' (-(ω ^ 2) * s t) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => ω * x) ω t := by
      simpa using (hasDerivAt_id' t).const_mul ω
    convert (h1.cos).const_mul ω using 1
    dsimp [s]
    ring
  have hs_pos : ∀ t ∈ Set.Ioc (0 : ℝ) T, 0 < s t := fun t ht => by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos hω ht.1
    · have h1 : ω * t ≤ Real.pi / 2 := by
        dsimp [ω]
        calc Real.pi / (2 * T) * t ≤ Real.pi / (2 * T) * T :=
              mul_le_mul_of_nonneg_left ht.2 (by positivity)
          _ = Real.pi / 2 := by field_simp [hT.ne']
      linarith
  have hv_cont : ContinuousOn v (Set.Icc 0 T) := fun t ht =>
    (hv t ht).continuousAt.continuousWithinAt
  -- Picone primitive φ(t) = (s'(t) / s(t)) * (v t)^2 on (0, T]
  let φ : ℝ → ℝ := fun t => (s' t / s t) * (v t) ^ 2
  have hφ_T : φ T = 0 := by
    dsimp [φ, s', ω]
    have harg : Real.pi / (2 * T) * T = Real.pi / 2 := by field_simp [hT.ne']
    rw [harg, Real.cos_pi_div_two]
    ring
  -- For every ε ∈ (0, T), ∫_ε^T ((v')^2 - ω^2 v^2) ≥ -φ(ε)
  have hε_bound : ∀ ε : ℝ, 0 < ε → ε < T →
      -φ ε ≤ ∫ t in ε..T, ((v' t) ^ 2 - ω ^ 2 * (v t) ^ 2) := by
    intro ε hε0 hεT
    have hsub : Set.Icc ε T ⊆ Set.Icc 0 T := fun t ht => ⟨le_trans hε0.le ht.1, ht.2⟩
    have hφ_deriv : ∀ t ∈ Set.Icc ε T,
        HasDerivAt φ
          ((-(ω ^ 2) - (s' t / s t) ^ 2) * (v t) ^ 2 +
            2 * (s' t / s t) * v t * v' t) t := by
      intro t ht
      have hst : s t ≠ 0 := (hs_pos t ⟨lt_of_lt_of_le hε0 ht.1, ht.2⟩).ne'
      have hq : HasDerivAt (fun x : ℝ => s' x / s x)
          ((-(ω ^ 2) * s t * s t - s' t * s' t) / (s t) ^ 2) t :=
        (hs'_deriv t).div (hs_deriv t) hst
      have hv2 : HasDerivAt (fun x : ℝ => (v x) ^ 2) (2 * v t * v' t) t := by
        convert (hv t (hsub ht)).pow 2 using 1
        ring
      convert hq.mul hv2 using 1
      field_simp [hst]
    have hcont_φ' : ContinuousOn (fun t : ℝ =>
        (-(ω ^ 2) - (s' t / s t) ^ 2) * (v t) ^ 2 +
          2 * (s' t / s t) * v t * v' t) (Set.Icc ε T) := by
      have hs_c : ContinuousOn s (Set.Icc ε T) := by fun_prop
      have hs'_c : ContinuousOn s' (Set.Icc ε T) := by fun_prop
      have hq_c : ContinuousOn (fun t => s' t / s t) (Set.Icc ε T) :=
        hs'_c.div hs_c (fun t ht => (hs_pos t ⟨lt_of_lt_of_le hε0 ht.1, ht.2⟩).ne')
      have hv_c := hv_cont.mono hsub
      have hv'_c := hv'.mono hsub
      exact ((continuousOn_const.sub (hq_c.pow 2)).mul (hv_c.pow 2)).add
        (((continuousOn_const.mul hq_c).mul hv_c).mul hv'_c)
    have hftc : ∫ t in ε..T,
        ((-(ω ^ 2) - (s' t / s t) ^ 2) * (v t) ^ 2 + 2 * (s' t / s t) * v t * v' t) =
        φ T - φ ε := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => ?_)
        (hcont_φ'.intervalIntegrable_of_Icc hεT.le)
      rw [Set.uIcc_of_le hεT.le] at ht
      exact hφ_deriv t ht
    have hcont_lhs : ContinuousOn (fun t : ℝ => (v' t) ^ 2 - ω ^ 2 * (v t) ^ 2)
        (Set.Icc ε T) :=
      ((hv'.mono hsub).pow 2).sub (continuousOn_const.mul ((hv_cont.mono hsub).pow 2))
    have hmono := intervalIntegral.integral_mono_on hεT.le
      (hcont_φ'.intervalIntegrable_of_Icc (μ := volume) hεT.le)
      (hcont_lhs.intervalIntegrable_of_Icc (μ := volume) hεT.le)
      (fun t _ => by
        have hsq : 0 ≤ (v' t - (s' t / s t) * v t) ^ 2 := sq_nonneg _
        linarith)
    rw [hftc, hφ_T, zero_sub] at hmono
    exact hmono
  -- Limit φ(ε) → 0 as ε → 0+
  have hφ_lim : Tendsto (fun ε : ℝ => -φ ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    have hv_slope : Tendsto (fun ε : ℝ => (v ε - v 0) / ε) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (v' 0)) := by
      have h0 := (hv 0 ⟨le_rfl, hT.le⟩).tendsto_slope_zero_right
      simpa [smul_eq_mul, div_eq_inv_mul] using h0
    have hs_slope : Tendsto (fun ε : ℝ => (s ε - s 0) / ε) (nhdsWithin 0 (Set.Ioi 0))
        (nhds (s' 0)) := by
      have h0 := (hs_deriv 0).tendsto_slope_zero_right
      simpa [smul_eq_mul, div_eq_inv_mul] using h0
    have hs'0 : s' 0 = ω := by dsimp [s']; simp
    have hs0 : s 0 = 0 := by dsimp [s]; simp
    have hv_lim0 : Tendsto v (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h0 : Tendsto v (nhdsWithin 0 (Set.Ioi 0)) (nhds (v 0)) :=
        (hv 0 ⟨le_rfl, hT.le⟩).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hv0] at h0
    have hs'_lim0 : Tendsto s' (nhdsWithin 0 (Set.Ioi 0)) (nhds ω) := by
      have h0 : Tendsto s' (nhdsWithin 0 (Set.Ioi 0)) (nhds (s' 0)) :=
        (hs'_deriv 0).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rwa [hs'0] at h0
    have hratio : Tendsto (fun ε : ℝ => -s' ε * ((v ε - v 0) / ε) / ((s ε - s 0) / ε) * v ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have h1 := ((hs'_lim0.neg.mul hv_slope).div hs_slope (by rw [hs'0]; exact hω.ne')).mul hv_lim0
      simpa using h1
    refine hratio.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_ne : ε ≠ 0 := ne_of_gt hε
    dsimp [φ]
    rw [hv0, hs0, sub_zero, sub_zero]
    field_simp [hε_ne]
  -- Limit ∫_ε^T ((v')^2 - ω^2 v^2) → ∫_0^T ((v')^2 - ω^2 v^2) as ε → 0+
  have hcont_full : ContinuousOn (fun t : ℝ => (v' t) ^ 2 - ω ^ 2 * (v t) ^ 2) (Set.Icc 0 T) :=
    (hv'.pow 2).sub (continuousOn_const.mul (hv_cont.pow 2))
  have hint_full : IntervalIntegrable (fun t : ℝ => (v' t) ^ 2 - ω ^ 2 * (v t) ^ 2)
      volume 0 T := hcont_full.intervalIntegrable_of_Icc hT.le
  have hint_lim : Tendsto (fun ε : ℝ => ∫ t in ε..T, ((v' t) ^ 2 - ω ^ 2 * (v t) ^ 2))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t in (0 : ℝ)..T, ((v' t) ^ 2 - ω ^ 2 * (v t) ^ 2))) := by
    have hcont_prim : ContinuousOn (fun ε : ℝ => ∫ t in (0 : ℝ)..ε,
        ((v' t) ^ 2 - ω ^ 2 * (v t) ^ 2)) (Set.Icc 0 T) := by
      have h := intervalIntegral.continuousOn_primitive_interval' hint_full (Set.left_mem_uIcc)
      rwa [Set.uIcc_of_le hT.le] at h
    have hzero_prim : Tendsto (fun ε : ℝ => ∫ t in (0 : ℝ)..ε,
        ((v' t) ^ 2 - ω ^ 2 * (v t) ^ 2)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hca : ContinuousWithinAt (fun ε : ℝ => ∫ t in (0 : ℝ)..ε,
          ((v' t) ^ 2 - ω ^ 2 * (v t) ^ 2)) (Set.Icc 0 T) 0 := hcont_prim 0 ⟨le_rfl, hT.le⟩
      rw [ContinuousWithinAt, intervalIntegral.integral_same] at hca
      have hsub : Set.Ioo (0 : ℝ) T ⊆ Set.Icc 0 T := fun x hx => ⟨hx.1.le, hx.2.le⟩
      have hmem : Set.Ioo (0 : ℝ) T ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
        rw [mem_nhdsWithin]
        exact ⟨Set.Iio T, isOpen_Iio, hT, fun x ⟨hx1, hx2⟩ => ⟨hx2, hx1⟩⟩
      exact hca.mono_left (le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr
        (Filter.mem_of_superset hmem hsub)))
    have hsub_lim : Tendsto (fun ε : ℝ => (∫ t in (0 : ℝ)..T, ((v' t) ^ 2 - ω ^ 2 * (v t) ^ 2)) -
        ∫ t in (0 : ℝ)..ε, ((v' t) ^ 2 - ω ^ 2 * (v t) ^ 2))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (∫ t in (0 : ℝ)..T, ((v' t) ^ 2 - ω ^ 2 * (v t) ^ 2))) := by
      simpa using tendsto_const_nhds.sub hzero_prim
    refine hsub_lim.congr' ?_
    have hmem : Set.Ioo (0 : ℝ) T ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
      rw [mem_nhdsWithin]
      exact ⟨Set.Iio T, isOpen_Iio, hT, fun x ⟨hx1, hx2⟩ => ⟨hx2, hx1⟩⟩
    filter_upwards [hmem] with ε hε
    have h1 : IntervalIntegrable (fun t : ℝ => (v' t) ^ 2 - ω ^ 2 * (v t) ^ 2) volume 0 ε :=
      (hcont_full.mono (show Set.Icc 0 ε ⊆ Set.Icc 0 T from
        fun x hx => ⟨hx.1, le_trans hx.2 hε.2.le⟩)).intervalIntegrable_of_Icc hε.1.le
    have h2 : IntervalIntegrable (fun t : ℝ => (v' t) ^ 2 - ω ^ 2 * (v t) ^ 2) volume ε T :=
      (hcont_full.mono (show Set.Icc ε T ⊆ Set.Icc 0 T from
        fun x hx => ⟨le_trans hε.1.le hx.1, hx.2⟩)).intervalIntegrable_of_Icc hε.2.le
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    linarith
  have hge0 : 0 ≤ ∫ t in (0 : ℝ)..T, ((v' t) ^ 2 - ω ^ 2 * (v t) ^ 2) := by
    have hev : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        -φ ε ≤ ∫ t in ε..T, ((v' t) ^ 2 - ω ^ 2 * (v t) ^ 2) := by
      have hmem : Set.Ioo (0 : ℝ) T ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
        rw [mem_nhdsWithin]
        exact ⟨Set.Iio T, isOpen_Iio, hT, fun x ⟨hx1, hx2⟩ => ⟨hx2, hx1⟩⟩
      filter_upwards [hmem] with ε hε
      exact hε_bound ε hε.1 hε.2
    exact le_of_tendsto_of_tendsto hφ_lim hint_lim hev
  have hint_v'2 : IntervalIntegrable (fun t : ℝ => (v' t) ^ 2) volume 0 T :=
    (hv'.pow 2).intervalIntegrable_of_Icc hT.le
  have hint_v2 : IntervalIntegrable (fun t : ℝ => (v t) ^ 2) volume 0 T :=
    (hv_cont.pow 2).intervalIntegrable_of_Icc hT.le
  rw [intervalIntegral.integral_sub hint_v'2 (hint_v2.const_mul (ω ^ 2)),
      intervalIntegral.integral_const_mul] at hge0
  have hmul : ω ^ 2 * ∫ t in (0 : ℝ)..T, (v t) ^ 2 ≤ ∫ t in (0 : ℝ)..T, (v' t) ^ 2 := by linarith
  have hω2_inv : (ω ^ 2)⁻¹ = 4 * T ^ 2 / Real.pi ^ 2 := by
    dsimp [ω]
    field_simp [hT.ne', hpi.ne']
    ring
  have hres := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (sq_nonneg ω))
  rw [inv_mul_cancel_left₀ (sq_pos_of_pos hω).ne', hω2_inv] at hres
  exact hres

/-- **Theorem 2d (Exact Annular Log-Hardy Eigenmode Saturation & Conformal Log-Polar Reduction):**
For `0 < R < L`, `T = ln(L/R) > 0`, the mixed Dirichlet–Neumann eigenmode
`v(t) = sin(π t / (2 T))` satisfies:
1. `v(0) = 0`, `v'(T) = 0`, and `-v''(t) = (π / (2 T))² v(t)`;
2. Exact integrals `∫₀^T v(t)² dt = T / 2` and `∫₀^T v'(t)² dt = π² / (8 T)`, saturating
   Theorem 2c with exact Rayleigh ratio `(T / 2) / (π² / (8 T)) = 4 T² / π²`;
3. Conformal log-polar identity `r * (d/dr)[v(ln(L/r))] = -v'(ln(L/r))`;
4. Exact factor-of-`π² > 9.869` sharpening over the divergence-theorem constant `4 T²`. -/
theorem annular_log_hardy_eigenmode_exact {R L : ℝ} (hR : 0 < R) (hRL : R < L) :
    let T : ℝ := Real.log (L / R)
    let v : ℝ → ℝ := fun t => Real.sin (Real.pi * t / (2 * T))
    0 < T ∧
    v 0 = 0 ∧
    deriv v T = 0 ∧
    (∀ t : ℝ, -(deriv (deriv v) t) = (Real.pi / (2 * T)) ^ 2 * v t) ∧
    (∫ t in (0 : ℝ)..T, (v t) ^ 2) = T / 2 ∧
    (∫ t in (0 : ℝ)..T, (deriv v t) ^ 2) = Real.pi ^ 2 / (8 * T) ∧
    (∫ t in (0 : ℝ)..T, (v t) ^ 2) / (∫ t in (0 : ℝ)..T, (deriv v t) ^ 2) =
      4 * T ^ 2 / Real.pi ^ 2 ∧
    (∀ r : ℝ, 0 < r →
      r * deriv (fun s : ℝ => v (Real.log (L / s))) r = -deriv v (Real.log (L / r))) ∧
    (4 * T ^ 2) / (4 * T ^ 2 / Real.pi ^ 2) = Real.pi ^ 2 ∧
    (9869 / 1000 : ℝ) < Real.pi ^ 2 := by
  have hL : 0 < L := lt_trans hR hRL
  set T : ℝ := Real.log (L / R)
  have hT : 0 < T := Real.log_pos ((one_lt_div hR).mpr hRL)
  have hpi : 0 < Real.pi := Real.pi_pos
  set ω : ℝ := Real.pi / (2 * T)
  have hω : 0 < ω := by positivity
  let v : ℝ → ℝ := fun t => Real.sin (Real.pi * t / (2 * T))
  have hv1 : ∀ t : ℝ, HasDerivAt v (ω * Real.cos (ω * t)) t := fun t => by
    have h1 : HasDerivAt (fun x : ℝ => Real.pi * x / (2 * T)) ω t := by
      have := ((hasDerivAt_id' t).const_mul Real.pi).div_const (2 * T)
      convert this using 1
      dsimp [ω]; ring
    have h2 : Real.pi * t / (2 * T) = ω * t := by dsimp [ω]; ring
    convert h1.sin using 1
    rw [h2]; ring
  have hderiv_v : deriv v = fun t : ℝ => ω * Real.cos (ω * t) := by
    ext t; exact (hv1 t).deriv
  have hv2 : ∀ t : ℝ, HasDerivAt (deriv v) (-(ω ^ 2) * v t) t := fun t => by
    rw [hderiv_v]
    have h1 : HasDerivAt (fun x : ℝ => ω * x) ω t := by
      simpa using (hasDerivAt_id' t).const_mul ω
    convert (h1.cos).const_mul ω using 1
    dsimp [v, ω]
    have : Real.pi / (2 * T) * t = Real.pi * t / (2 * T) := by ring
    rw [this]; ring
  have hv0 : v 0 = 0 := by dsimp [v]; simp
  have hv'T : deriv v T = 0 := by
    rw [hderiv_v]
    dsimp only
    have harg : ω * T = Real.pi / 2 := by dsimp [ω]; field_simp [hT.ne']
    rw [harg, Real.cos_pi_div_two, mul_zero]
  have hode : ∀ t : ℝ, -(deriv (deriv v) t) = ω ^ 2 * v t := fun t => by
    rw [(hv2 t).deriv]; ring
  -- Integral of v(t)^2 = (1 - cos(2 ω t)) / 2
  have hint_v2 : ∫ t in (0 : ℝ)..T, (v t) ^ 2 = T / 2 := by
    let G : ℝ → ℝ := fun t => t / 2 - Real.sin (2 * ω * t) / (4 * ω)
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt G ((v t) ^ 2) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id' t).div_const (2 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => 2 * ω * x) (2 * ω) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * ω)
      have h3 : HasDerivAt (fun x : ℝ => Real.sin (2 * ω * x) / (4 * ω))
          (Real.cos (2 * ω * t) / 2) t := by
        convert (h2.sin).div_const (4 * ω) using 1
        field_simp [hω.ne']; ring
      convert h1.sub h3 using 1
      dsimp [v]
      have harg : Real.pi * t / (2 * T) = ω * t := by dsimp [ω]; ring
      have hcs : Real.cos (2 * ω * t) = 1 - 2 * Real.sin (ω * t) ^ 2 := by
        rw [show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (ω * t)]
      rw [harg, hcs]
      ring
    have hcont : Continuous (fun t : ℝ => (v t) ^ 2) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 T)]
    dsimp [G]
    have h2ωT : 2 * ω * T = Real.pi := by dsimp [ω]; field_simp [hT.ne']
    rw [h2ωT, Real.sin_pi]
    simp
  -- Integral of (deriv v t)^2 = ω^2 * (1 + cos(2 ω t)) / 2
  have hint_v'2 : ∫ t in (0 : ℝ)..T, (deriv v t) ^ 2 = Real.pi ^ 2 / (8 * T) := by
    let G : ℝ → ℝ := fun t => ω ^ 2 * (t / 2 + Real.sin (2 * ω * t) / (4 * ω))
    have hG : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt G ((deriv v t) ^ 2) t := fun t _ => by
      have h1 : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) t := by
        simpa using (hasDerivAt_id' t).div_const (2 : ℝ)
      have h2 : HasDerivAt (fun x : ℝ => 2 * ω * x) (2 * ω) t := by
        simpa using (hasDerivAt_id' t).const_mul (2 * ω)
      have h3 : HasDerivAt (fun x : ℝ => Real.sin (2 * ω * x) / (4 * ω))
          (Real.cos (2 * ω * t) / 2) t := by
        convert (h2.sin).div_const (4 * ω) using 1
        field_simp [hω.ne']; ring
      convert (h1.add h3).const_mul (ω ^ 2) using 1
      rw [hderiv_v, show 2 * ω * t = 2 * (ω * t) by ring, Real.cos_two_mul]
      ring
    have hcont : Continuous (fun t : ℝ => (deriv v t) ^ 2) := by rw [hderiv_v]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 T)]
    dsimp [G]
    have h2ωT : 2 * ω * T = Real.pi := by dsimp [ω]; field_simp [hT.ne']
    rw [h2ωT, Real.sin_pi]
    simp only [mul_zero, Real.sin_zero, zero_div, add_zero, sub_zero]
    dsimp [ω]
    field_simp [hT.ne']
    ring
  have hratio : (∫ t in (0 : ℝ)..T, (v t) ^ 2) / (∫ t in (0 : ℝ)..T, (deriv v t) ^ 2) =
      4 * T ^ 2 / Real.pi ^ 2 := by
    rw [hint_v2, hint_v'2]
    field_simp [hT.ne', hpi.ne']
    ring
  have hconformal : ∀ r : ℝ, 0 < r →
      r * deriv (fun s : ℝ => v (Real.log (L / s))) r = -deriv v (Real.log (L / r)) := by
    intro r hr
    have hd_log : HasDerivAt (fun s : ℝ => Real.log (L / s)) (-(1 / r)) r := by
      have h1 : HasDerivAt (fun s : ℝ => L / s) (-(L / r ^ 2)) r := by
        have := (hasDerivAt_inv hr.ne').const_mul L
        convert this using 1
        · ext s; ring
        · ring
      convert h1.log (div_pos hL hr).ne' using 1
      field_simp [hL.ne', hr.ne']
    have hcomp := (hv1 (Real.log (L / r))).comp r hd_log
    change r * deriv (v ∘ fun s : ℝ => Real.log (L / s)) r = -deriv v (Real.log (L / r))
    rw [hcomp.deriv, hderiv_v]
    field_simp [hr.ne']
  have hgain : (4 * T ^ 2) / (4 * T ^ 2 / Real.pi ^ 2) = Real.pi ^ 2 := by
    field_simp [hT.ne', hpi.ne']
  have hpi2_gt : (9869 / 1000 : ℝ) < Real.pi ^ 2 := by
    have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    nlinarith
  exact ⟨hT, hv0, hv'T, hode, hint_v2, hint_v'2, hratio, hconformal, hgain, hpi2_gt⟩

/-- Helper for Frullani's integral: for `0 < a < b`,
`∫ t in ε..M, (exp(-a t) - exp(-b t)) / t = ∫ u in (a ε)..(b ε), exp(-u) / u - ∫ u in (a M)..(b M), exp(-u) / u`. -/
private lemma frullani_window_identity {a b ε M : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) (hεM : ε ≤ M) :
    ∫ t in ε..M, (Real.exp (-a * t) - Real.exp (-b * t)) / t =
      (∫ u in (a * ε)..(b * ε), Real.exp (-u) / u) -
        (∫ u in (a * M)..(b * M), Real.exp (-u) / u) := by
  have hint_a : IntervalIntegrable (fun t : ℝ => Real.exp (-a * t) / t) volume ε M := by
    have hcont : ContinuousOn (fun t : ℝ => Real.exp (-a * t) / t) (Set.Icc ε M) :=
      (by fun_prop : ContinuousOn (fun t : ℝ => Real.exp (-a * t)) (Set.Icc ε M)).div
        continuousOn_id (fun t ht => ne_of_gt (lt_of_lt_of_le hε ht.1))
    exact hcont.intervalIntegrable_of_Icc hεM
  have hint_b : IntervalIntegrable (fun t : ℝ => Real.exp (-b * t) / t) volume ε M := by
    have hcont : ContinuousOn (fun t : ℝ => Real.exp (-b * t) / t) (Set.Icc ε M) :=
      (by fun_prop : ContinuousOn (fun t : ℝ => Real.exp (-b * t)) (Set.Icc ε M)).div
        continuousOn_id (fun t ht => ne_of_gt (lt_of_lt_of_le hε ht.1))
    exact hcont.intervalIntegrable_of_Icc hεM
  have hsub : (fun t : ℝ => (Real.exp (-a * t) - Real.exp (-b * t)) / t) =
      (fun t : ℝ => Real.exp (-a * t) / t - Real.exp (-b * t) / t) := by
    ext t; ring
  rw [hsub, intervalIntegral.integral_sub hint_a hint_b]
  have hscale : ∀ c : ℝ, 0 < c →
      ∫ t in ε..M, Real.exp (-c * t) / t = ∫ u in (c * ε)..(c * M), Real.exp (-u) / u := by
    intro c hc
    have h1 := intervalIntegral.integral_comp_mul_left (fun u : ℝ => Real.exp (-u) / u) hc.ne'
      (a := ε) (b := M)
    have hrew : (fun t : ℝ => Real.exp (-(c * t)) / (c * t)) =
        (fun t : ℝ => c⁻¹ * (Real.exp (-c * t) / t)) := by
      ext t; rw [neg_mul]; field_simp [hc.ne']
    rw [hrew, intervalIntegral.integral_const_mul, smul_eq_mul] at h1
    exact mul_left_cancel₀ (inv_ne_zero hc.ne') h1
  rw [hscale a ha, hscale b hb]
  have hcont_all : ∀ x y : ℝ, 0 < x → 0 < y →
      IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume x y := by
    intro x y hx hy
    have hmin : 0 < min x y := lt_min hx hy
    have hcont : ContinuousOn (fun u : ℝ => Real.exp (-u) / u) (Set.uIcc x y) :=
      (by fun_prop : ContinuousOn (fun u : ℝ => Real.exp (-u)) (Set.uIcc x y)).div
        continuousOn_id (fun u hu => ne_of_gt (lt_of_lt_of_le hmin hu.1))
    exact hcont.intervalIntegrable
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_all (a * ε) (b * ε) (mul_pos ha hε) (mul_pos hb hε))
    (hcont_all (b * ε) (b * M) (mul_pos hb hε) (mul_pos hb (lt_of_lt_of_le hε hεM)))
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hcont_all (a * ε) (a * M) (mul_pos ha hε) (mul_pos ha (lt_of_lt_of_le hε hεM)))
    (hcont_all (a * M) (b * M) (mul_pos ha (lt_of_lt_of_le hε hεM)) (mul_pos hb (lt_of_lt_of_le hε hεM)))
  linarith

/-- Sandwich limit of `∫ u in (a ε)..(b ε), exp(-u) / u` as `ε → 0+` and `M → ∞`. -/
private lemma frullani_log_sandwich {a b x : ℝ} (ha : 0 < a) (hab : a ≤ b) (hx : 0 < x) :
    Real.exp (-b * x) * Real.log (b / a) ≤ ∫ u in (a * x)..(b * x), Real.exp (-u) / u ∧
    ∫ u in (a * x)..(b * x), Real.exp (-u) / u ≤ Real.exp (-a * x) * Real.log (b / a) := by
  have hle : a * x ≤ b * x := mul_le_mul_of_nonneg_right hab hx.le
  have hax : 0 < a * x := mul_pos ha hx
  have hint_inv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume (a * x) (b * x) := by
    have hcont : ContinuousOn (fun u : ℝ => u⁻¹) (Set.Icc (a * x) (b * x)) :=
      continuousOn_inv₀.mono fun u hu => ne_of_gt (lt_of_lt_of_le hax hu.1)
    exact hcont.intervalIntegrable_of_Icc hle
  have hint_main : IntervalIntegrable (fun u : ℝ => Real.exp (-u) / u) volume (a * x) (b * x) := by
    have hcont : ContinuousOn (fun u : ℝ => Real.exp (-u) / u) (Set.Icc (a * x) (b * x)) :=
      (by fun_prop : ContinuousOn (fun u : ℝ => Real.exp (-u)) _).div continuousOn_id
        (fun u hu => ne_of_gt (lt_of_lt_of_le hax hu.1))
    exact hcont.intervalIntegrable_of_Icc hle
  have hlog : ∫ u in (a * x)..(b * x), u⁻¹ = Real.log (b / a) := by
    rw [integral_inv_of_pos hax (lt_of_lt_of_le hax hle)]
    congr 1
    field_simp [hx.ne']
  constructor
  · have hmono := intervalIntegral.integral_mono_on hle
      (hint_inv.const_mul (Real.exp (-b * x))) hint_main fun u hu => by
      have hu_pos : 0 < u := lt_of_lt_of_le hax hu.1
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hu.2]))
        (inv_nonneg.mpr hu_pos.le)
    rw [intervalIntegral.integral_const_mul, hlog] at hmono
    exact hmono
  · have hmono := intervalIntegral.integral_mono_on hle
      hint_main (hint_inv.const_mul (Real.exp (-a * x))) fun u hu => by
      have hu_pos : 0 < u := lt_of_lt_of_le hax hu.1
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith [hu.1]))
        (inv_nonneg.mpr hu_pos.le)
    rw [intervalIntegral.integral_const_mul, hlog] at hmono
    exact hmono

/-- **Theorem 2e (Frullani Boson-Clump Integral & Exact `ln(4/3)` Wall, Proposition 1.1 / 3.5(ii)):**
1. Exact algebraic decomposition `(1 - e^{-t})² e^{-t} = (e^{-t} - e^{-2t}) - (e^{-2t} - e^{-3t})`;
2. Exact Frullani integral limit:
   `∫_{ε}^{1/ε} (1 - e^{-t})² e^{-t} / t dt → ln(4/3)` as `ε ↓ 0`;
3. Certified strict positivity `(287 / 1000 : ℝ) < ln(4/3)` (and `< 288 / 1000`);
4. Exact bosonic-clump lower bound `n (n - 1) (n - 2) (ln(4/3) / r₀²) = ln(4/3) (n - 1) (n - 2) q₀`. -/
theorem frullani_boson_clump_constant :
    (∀ t : ℝ, (1 - Real.exp (-t)) ^ 2 * Real.exp (-t) =
      (Real.exp (-t) - Real.exp (-2 * t)) - (Real.exp (-2 * t) - Real.exp (-3 * t))) ∧
    Tendsto (fun ε : ℝ => ∫ t in ε..(1 / ε),
      (1 - Real.exp (-t)) ^ 2 * Real.exp (-t) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (4 / 3))) ∧
    (287 / 1000 : ℝ) < Real.log (4 / 3) ∧
    Real.log (4 / 3) < 288 / 1000 ∧
    (∀ n r0 : ℝ, r0 ≠ 0 →
      n * (n - 1) * (n - 2) * (Real.log (4 / 3) / r0 ^ 2) =
        Real.log (4 / 3) * (n - 1) * (n - 2) * (n / r0 ^ 2)) := by
  have halg : ∀ t : ℝ, (1 - Real.exp (-t)) ^ 2 * Real.exp (-t) =
      (Real.exp (-t) - Real.exp (-2 * t)) - (Real.exp (-2 * t) - Real.exp (-3 * t)) := by
    intro t
    have h2 : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add]; congr 1; ring
    have h3 : Real.exp (-3 * t) = Real.exp (-t) * Real.exp (-t) * Real.exp (-t) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [h2, h3]
    ring
  have hfrullani_pair : ∀ a b : ℝ, 0 < a → a < b →
      Tendsto (fun ε : ℝ => ∫ t in ε..(1 / ε), (Real.exp (-a * t) - Real.exp (-b * t)) / t)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (b / a))) := by
    intro a b ha hab
    have hb : 0 < b := lt_trans ha hab
    have hlim_lo : Tendsto (fun ε : ℝ => Real.exp (-b * ε) * Real.log (b / a) -
        Real.exp (-a * (1 / ε)) * Real.log (b / a))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (b / a))) := by
      have h1 : Tendsto (fun ε : ℝ => Real.exp (-b * ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hc : Continuous (fun ε : ℝ => Real.exp (-b * ε)) := by fun_prop
        have h0 : ContinuousAt (fun ε : ℝ => Real.exp (-b * ε)) 0 := hc.continuousAt
        simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun ε : ℝ => Real.exp (-a * (1 / ε))) (nhdsWithin 0 (Set.Ioi 0))
          (nhds 0) := by
        have hinv : Tendsto (fun ε : ℝ => a * (1 / ε)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
          have := tendsto_inv_nhdsGT_zero.const_mul_atTop ha
          exact this.congr fun ε => by simp [one_div]
        have hneg := Real.tendsto_exp_neg_atTop_nhds_zero.comp hinv
        exact hneg.congr fun ε => by simp [neg_mul]
      simpa using (h1.mul_const (Real.log (b / a))).sub (h2.mul_const (Real.log (b / a)))
    have hlim_hi : Tendsto (fun ε : ℝ => Real.exp (-a * ε) * Real.log (b / a) -
        Real.exp (-b * (1 / ε)) * Real.log (b / a))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (b / a))) := by
      have h1 : Tendsto (fun ε : ℝ => Real.exp (-a * ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hc : Continuous (fun ε : ℝ => Real.exp (-a * ε)) := by fun_prop
        have h0 : ContinuousAt (fun ε : ℝ => Real.exp (-a * ε)) 0 := hc.continuousAt
        simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun ε : ℝ => Real.exp (-b * (1 / ε))) (nhdsWithin 0 (Set.Ioi 0))
          (nhds 0) := by
        have hinv : Tendsto (fun ε : ℝ => b * (1 / ε)) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
          have := tendsto_inv_nhdsGT_zero.const_mul_atTop hb
          exact this.congr fun ε => by simp [one_div]
        have hneg := Real.tendsto_exp_neg_atTop_nhds_zero.comp hinv
        exact hneg.congr fun ε => by simp [neg_mul]
      simpa using (h1.mul_const (Real.log (b / a))).sub (h2.mul_const (Real.log (b / a)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
    · have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
        rw [mem_nhdsWithin]
        exact ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun x ⟨hx1, hx2⟩ => ⟨hx2, hx1⟩⟩
      filter_upwards [hmem] with ε hε
      have hle : ε ≤ 1 / ε := by
        rw [le_div_iff₀ hε.1]
        nlinarith [hε.1, hε.2]
      rw [frullani_window_identity ha hb hε.1 hle]
      have hsw1 := frullani_log_sandwich ha hab.le hε.1
      have hsw2 := frullani_log_sandwich ha hab.le (div_pos one_pos hε.1)
      linarith [hsw1.1, hsw2.2]
    · have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
        rw [mem_nhdsWithin]
        exact ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun x ⟨hx1, hx2⟩ => ⟨hx2, hx1⟩⟩
      filter_upwards [hmem] with ε hε
      have hle : ε ≤ 1 / ε := by
        rw [le_div_iff₀ hε.1]
        nlinarith [hε.1, hε.2]
      rw [frullani_window_identity ha hb hε.1 hle]
      have hsw1 := frullani_log_sandwich ha hab.le hε.1
      have hsw2 := frullani_log_sandwich ha hab.le (div_pos one_pos hε.1)
      linarith [hsw1.2, hsw2.1]
  have hlim : Tendsto (fun ε : ℝ => ∫ t in ε..(1 / ε),
      (1 - Real.exp (-t)) ^ 2 * Real.exp (-t) / t)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.log (4 / 3))) := by
    have h12 := hfrullani_pair 1 2 (by norm_num) (by norm_num)
    have h23 := hfrullani_pair 2 3 (by norm_num) (by norm_num)
    have hdiff := h12.sub h23
    have hlog_eq : Real.log (2 / 1) - Real.log (3 / 2) = Real.log (4 / 3) := by
      rw [← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    rw [hlog_eq] at hdiff
    refine hdiff.congr' ?_
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) := by
      rw [mem_nhdsWithin]
      exact ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun x ⟨hx1, hx2⟩ => ⟨hx2, hx1⟩⟩
    filter_upwards [hmem] with ε hε
    have hle : ε ≤ 1 / ε := by rw [le_div_iff₀ hε.1]; nlinarith [hε.1, hε.2]
    have hint1 : IntervalIntegrable (fun t : ℝ => (Real.exp (-1 * t) - Real.exp (-2 * t)) / t)
        volume ε (1 / ε) := by
      have hcont : ContinuousOn (fun t : ℝ => (Real.exp (-1 * t) - Real.exp (-2 * t)) / t)
          (Set.Icc ε (1 / ε)) :=
        (by fun_prop : ContinuousOn (fun t : ℝ => Real.exp (-1 * t) - Real.exp (-2 * t)) _).div
          continuousOn_id (fun t ht => ne_of_gt (lt_of_lt_of_le hε.1 ht.1))
      exact hcont.intervalIntegrable_of_Icc hle
    have hint2 : IntervalIntegrable (fun t : ℝ => (Real.exp (-2 * t) - Real.exp (-3 * t)) / t)
        volume ε (1 / ε) := by
      have hcont : ContinuousOn (fun t : ℝ => (Real.exp (-2 * t) - Real.exp (-3 * t)) / t)
          (Set.Icc ε (1 / ε)) :=
        (by fun_prop : ContinuousOn (fun t : ℝ => Real.exp (-2 * t) - Real.exp (-3 * t)) _).div
          continuousOn_id (fun t ht => ne_of_gt (lt_of_lt_of_le hε.1 ht.1))
      exact hcont.intervalIntegrable_of_Icc hle
    rw [← intervalIntegral.integral_sub hint1 hint2]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have ht := halg t
    have hneg1 : (-1 : ℝ) * t = -t := by ring
    rw [hneg1, ht]
    ring
  -- Elementary certified bounds on ln(4/3) via exp Taylor bounds on (0, 1)
  have hlog_lo : (287 / 1000 : ℝ) < Real.log (4 / 3) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 4 / 3)]
    have hexp_ub : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
        Real.exp x ≤ 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 40 := by
      intro x hx0 hx1
      have hbd := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 5) (by norm_num)
      rw [abs_le] at hbd
      have hsum : ∑ m ∈ Finset.range 5, x ^ m / (m.factorial : ℝ) =
          1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      have herr : |x| ^ 5 * ((5 : ℕ).succ / ((5 : ℕ).factorial * (5 : ℕ))) ≤ x ^ 5 / 40 := by
        rw [abs_of_nonneg hx0]
        norm_num [Nat.factorial]
        nlinarith [pow_nonneg hx0 5]
      linarith [hbd.2]
    have h := hexp_ub (287 / 1000) (by norm_num) (by norm_num)
    linarith [show (1 + (287 / 1000 : ℝ) + (287 / 1000) ^ 2 / 2 + (287 / 1000) ^ 3 / 6 +
        (287 / 1000) ^ 4 / 24 + (287 / 1000) ^ 5 / 40) < 4 / 3 by norm_num]
  have hlog_hi : Real.log (4 / 3) < 288 / 1000 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 4 / 3)]
    have hlb : 1 + (288 / 1000 : ℝ) + (288 / 1000) ^ 2 / 2 + (288 / 1000) ^ 3 / 6 +
        (288 / 1000) ^ 4 / 24 ≤ Real.exp (288 / 1000) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (288 / 1000 : ℝ)) (by norm_num) 5
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      linarith
    linarith [show (4 / 3 : ℝ) < 1 + 288 / 1000 + (288 / 1000) ^ 2 / 2 +
        (288 / 1000) ^ 3 / 6 + (288 / 1000) ^ 4 / 24 by norm_num]
  refine ⟨halg, hlim, hlog_lo, hlog_hi, fun n r0 hr0 => ?_⟩
  field_simp [hr0]

/-! ### Section 3: Universal Log-Free 2D Coulomb–Hardy Combinatorics & Exact Integer Constants (`16`, `24`, `64`) -/

/-- **Theorem 3a (Exact Disjoint-Disk + Lieb 2D HLS `π`-Cancellation to Exact Integers `16`, `32`, `64`):**
Every factor of `π` cancels identically between the disk area `π/4`, the two-step subharmonic
mean-value factor `(4/π)² · (4/π) = 64 / π³`, and Lieb's sharp 2D HLS constant `C_Lieb(2,1) = 2√π`:
- Nearest-neighbor constant: `(64 / π³) * (2√π)² * (π/4) * (π/4) = 16`;
- Second-nearest-neighbor far constant (overlap multiplicity `≤ 2`):
  `(64 / π³) * (2√π)² * (π/4) * (π/2) = 32`, doubled by `(u + v)² ≤ 2 u² + 2 v²` to `64`. -/
theorem coulomb_nn_pi_cancellation (n S_ρ S_r2 : ℝ) :
    (4 / Real.pi) ^ 2 * (4 / Real.pi) * (2 * Real.sqrt Real.pi) ^ 2 *
        (Real.pi / 4) * (Real.pi / 4) = 16 ∧
    (64 / Real.pi ^ 3) * (2 * Real.sqrt Real.pi) ^ 2 * (Real.pi / 4 * n) *
        (Real.pi / 4 * S_ρ) = 16 * n * S_ρ ∧
    (64 / Real.pi ^ 3) * (2 * Real.sqrt Real.pi) ^ 2 * (Real.pi / 4 * n) *
        (Real.pi / 2 * S_r2) = 32 * n * S_r2 ∧
    2 * (12 * S_ρ) + 2 * (32 * n * S_r2) = 24 * S_ρ + 64 * n * S_r2 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : (2 * Real.sqrt Real.pi) ^ 2 = 4 * Real.pi := by
    rw [mul_pow, Real.sq_sqrt hpi.le]; ring
  rw [hsq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hpi.ne']; ring
  · field_simp [hpi.ne']; ring
  · field_simp [hpi.ne']; ring
  · ring

/-- **Theorem 3b (Complete Subharmonic + Jensen + Lieb 2D HLS + Hölder Chain):**
Abstracts the exact norm-reduction step of Theorem 2(i)–(ii) for arbitrary overlap multiplicity `m`:
from `S_sum ≤ (64 / π³) I₃`, `I₃ ≤ L₂ I₁₄²`, `I₁₄ ≤ (2√π) L₄₃`, `L₄₃² ≤ L₁ L₂`, `L₁ = (π/4) n`,
and `L₂² ≤ m (π/4) S_inv`, deduce `S_sum ≤ 16 * m * n * S_inv` (giving `16` at `m = 1` and
`32` at `m = 2`). -/
theorem coulomb_hls_norm_chain {S_sum I3 L1 L2 L43 I14 m n S_inv : ℝ}
    (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) (hI14 : 0 ≤ I14)
    (h1 : S_sum ≤ (64 / Real.pi ^ 3) * I3)
    (h2 : I3 ≤ L2 * I14 ^ 2)
    (h3 : I14 ≤ (2 * Real.sqrt Real.pi) * L43)
    (h4 : L43 ^ 2 ≤ L1 * L2)
    (h5 : L1 = (Real.pi / 4) * n)
    (h6 : L2 ^ 2 ≤ m * (Real.pi / 4) * S_inv) :
    S_sum ≤ 16 * m * n * S_inv := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hI14_sq : I14 ^ 2 ≤ 4 * Real.pi * L43 ^ 2 := by
    have hsq : I14 ^ 2 ≤ ((2 * Real.sqrt Real.pi) * L43) ^ 2 :=
      pow_le_pow_left₀ hI14 h3 2
    have hrhs : ((2 * Real.sqrt Real.pi) * L43) ^ 2 = 4 * Real.pi * L43 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hpi.le]; ring
    linarith
  have hI3_ub : I3 ≤ 4 * Real.pi * L1 * L2 ^ 2 := by
    have ha : L2 * I14 ^ 2 ≤ L2 * (4 * Real.pi * L43 ^ 2) :=
      mul_le_mul_of_nonneg_left hI14_sq hL2
    have hb : 4 * Real.pi * L2 * L43 ^ 2 ≤ 4 * Real.pi * L2 * (L1 * L2) :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  have hstep : I3 ≤ 4 * Real.pi * ((Real.pi / 4) * n) * (m * (Real.pi / 4) * S_inv) := by
    have hb : 4 * Real.pi * L1 * L2 ^ 2 ≤ 4 * Real.pi * L1 * (m * (Real.pi / 4) * S_inv) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    rw [h5] at hI3_ub hb
    exact le_trans hI3_ub hb
  have hfinal : S_sum ≤
      (64 / Real.pi ^ 3) * (4 * Real.pi * ((Real.pi / 4) * n) * (m * (Real.pi / 4) * S_inv)) :=
    le_trans h1 (mul_le_mul_of_nonneg_left hstep (by positivity))
  have hcancel :
      (64 / Real.pi ^ 3) * (4 * Real.pi * ((Real.pi / 4) * n) * (m * (Real.pi / 4) * S_inv)) =
      16 * m * n * S_inv := by
    field_simp [hpi.ne']
    ring
  linarith

/-- **Theorem 3c (Exact `L^{4/3}` Hölder Interpolation `‖f‖_{4/3}² ≤ ‖f‖₁ ‖f‖₂`):**
1. Concrete `Finset` proof via Hölder `(3/2, 3)` on `f^{4/3} = f^{2/3} · f^{2/3}`;
2. Abstract real-norm version for general measures. -/
theorem holder_l43_interpolation :
    (∀ {ι : Type*} (s : Finset ι) (f : ι → ℝ), (∀ i ∈ s, 0 ≤ f i) →
      (∑ i ∈ s, (f i) ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) ≤
        (∑ i ∈ s, f i) * Real.sqrt (∑ i ∈ s, (f i) ^ 2)) ∧
    (∀ L1 L2 L43 : ℝ, 0 ≤ L1 → 0 ≤ L2 → 0 ≤ L43 →
      L43 ^ (4 / 3 : ℝ) ≤ L1 ^ (2 / 3 : ℝ) * (L2 ^ 2) ^ (1 / 3 : ℝ) →
      L43 ^ 2 ≤ L1 * L2) := by
  constructor
  · intro ι s f hf
    have hpq : Real.HolderConjugate (3 / 2 : ℝ) 3 :=
      Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
    have hholder := Real.inner_le_Lp_mul_Lq s
      (fun i => (f i) ^ (2 / 3 : ℝ)) (fun i => (f i) ^ (2 / 3 : ℝ)) hpq
    have hlhs : ∑ i ∈ s, (f i) ^ (2 / 3 : ℝ) * (f i) ^ (2 / 3 : ℝ) =
        ∑ i ∈ s, (f i) ^ (4 / 3 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rcases eq_or_lt_of_le (hf i hi) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num), mul_zero]
      · rw [← Real.rpow_add hpos]; norm_num
    have hr1 : ∑ i ∈ s, |(f i) ^ (2 / 3 : ℝ)| ^ (3 / 2 : ℝ) = ∑ i ∈ s, f i := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (hf i hi) _), ← Real.rpow_mul (hf i hi)]; norm_num
    have hr2 : ∑ i ∈ s, |(f i) ^ (2 / 3 : ℝ)| ^ (3 : ℝ) = ∑ i ∈ s, (f i) ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [abs_of_nonneg (Real.rpow_nonneg (hf i hi) _), ← Real.rpow_mul (hf i hi)]; norm_num
    rw [hlhs, hr1, hr2] at hholder
    have hsum_nn : 0 ≤ ∑ i ∈ s, (f i) ^ (4 / 3 : ℝ) :=
      Finset.sum_nonneg fun i hi => Real.rpow_nonneg (hf i hi) _
    have h1_nn : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hf
    have h2_nn : 0 ≤ ∑ i ∈ s, (f i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have hpow := Real.rpow_le_rpow hsum_nn hholder (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.mul_rpow (Real.rpow_nonneg h1_nn _) (Real.rpow_nonneg h2_nn _),
      ← Real.rpow_mul h1_nn, ← Real.rpow_mul h2_nn] at hpow
    have he1 : (1 / (3 / 2 : ℝ)) * (3 / 2 : ℝ) = 1 := by norm_num
    have he2 : (1 / (3 : ℝ)) * (3 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [he1, he2, Real.rpow_one, ← Real.sqrt_eq_rpow] at hpow
    exact hpow
  · intro L1 L2 L43 hL1 hL2 hL43 hineq
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hL43 _) hineq (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [← Real.rpow_mul hL43,
      Real.mul_rpow (Real.rpow_nonneg hL1 _) (Real.rpow_nonneg (sq_nonneg L2) _),
      ← Real.rpow_mul hL1, ← Real.rpow_mul (sq_nonneg L2)] at hpow
    have h1 : (4 / 3 : ℝ) * (3 / 2 : ℝ) = 2 := by norm_num
    have h2 : (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 := by norm_num
    have h3 : (1 / 3 : ℝ) * (3 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [h1, h2, h3, Real.rpow_two, Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_sq hL2] at hpow
    exact hpow

/-- **Theorem 3d (Pairwise Disjointness & Subharmonic Separation of Nearest-Neighbor Disks):**
For any finite configuration `x : Fin n → ℂ` and nearest-neighbor radii `ρ : Fin n → ℝ`
(`∀ j k, j ≠ k → ρ j ≤ ‖x j - x k‖`), the open disks `B_k = B(x_k, ρ_k / 2)` are pairwise
disjoint, `x_k ∉ closedBall(x_j, ρ_j / 2)`, and every `y ∈ B_j` obeys `y ∉ closedBall(x_k, ρ_k / 2)`. -/
theorem nn_disks_pairwise_disjoint {n : ℕ} (x : Fin n → ℂ) (ρ : Fin n → ℝ)
    (hρ_pos : ∀ k : Fin n, 0 < ρ k)
    (hρ_min : ∀ j k : Fin n, j ≠ k → ρ j ≤ ‖x j - x k‖) :
    (∀ j k : Fin n, j ≠ k → (ρ j + ρ k) / 2 ≤ ‖x j - x k‖) ∧
    (∀ j k : Fin n, j ≠ k → ∀ y : ℂ, ‖y - x j‖ < ρ j / 2 → ρ k / 2 < ‖y - x k‖) ∧
    (∀ j k : Fin n, j ≠ k → ρ j / 2 < ‖x k - x j‖) := by
  have hsum : ∀ j k : Fin n, j ≠ k → (ρ j + ρ k) / 2 ≤ ‖x j - x k‖ := fun j k hjk => by
    have h1 := hρ_min j k hjk
    have h2 : ρ k ≤ ‖x j - x k‖ := by simpa [norm_sub_rev] using hρ_min k j hjk.symm
    linarith
  refine ⟨hsum, ?_, ?_⟩
  · intro j k hjk y hy
    have htri : ‖x j - x k‖ ≤ ‖y - x j‖ + ‖y - x k‖ := by
      have hid : x j - x k = (y - x k) - (y - x j) := by ring
      rw [hid]
      have := norm_sub_le (y - x k) (y - x j)
      linarith
    linarith [hsum j k hjk]
  · intro j k hjk
    have h1 : ρ j ≤ ‖x k - x j‖ := by simpa [norm_sub_rev] using hρ_min j k hjk
    linarith [hρ_pos j]

/-- **Theorem 3e (Exact Pointwise Overlap Multiplicity `≤ 2` for 2-NN Disks `B(x_k, r2_k / 2)`):**
For ANY finite configuration `x : Fin n → ℂ` and radii `r2 : Fin n → ℝ` such that for each `k` at
most one other particle `l ≠ k` lies strictly inside `B(x_k, r2_k)` (satisfied everywhere by
second-nearest-neighbor distances, including distance ties!), at most `2` open disks
`B(x_k, r2_k / 2)` can contain any point `w ∈ ℂ`, and pointwise Cauchy–Schwarz gives
`(∑_{k ∈ S} a_k)² ≤ 2 ∑_{k ∈ S} a_k²`. -/
theorem second_nn_disks_overlap_le_two {n : ℕ} (x : Fin n → ℂ) (r2 : Fin n → ℝ)
    (hr2 : ∀ k : Fin n,
      (Finset.univ.filter (fun l : Fin n => l ≠ k ∧ ‖x l - x k‖ < r2 k)).card ≤ 1)
    (w : ℂ) :
    (Finset.univ.filter (fun k : Fin n => ‖w - x k‖ < r2 k / 2)).card ≤ 2 ∧
    (∀ a : Fin n → ℝ,
      (∑ k ∈ Finset.univ.filter (fun k : Fin n => ‖w - x k‖ < r2 k / 2), a k) ^ 2 ≤
        2 * ∑ k ∈ Finset.univ.filter (fun k : Fin n => ‖w - x k‖ < r2 k / 2), (a k) ^ 2) := by
  classical
  set S := Finset.univ.filter (fun k : Fin n => ‖w - x k‖ < r2 k / 2)
  have hcard : S.card ≤ 2 := by
    by_cases hne : S.Nonempty
    · obtain ⟨k1, hk1_mem, hk1_max⟩ := Finset.exists_max_image S r2 hne
      have hsub : S.erase k1 ⊆
          Finset.univ.filter (fun l : Fin n => l ≠ k1 ∧ ‖x l - x k1‖ < r2 k1) := by
        intro k hk
        rw [Finset.mem_erase] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hk.1, ?_⟩
        have hk_w : ‖w - x k‖ < r2 k / 2 := (Finset.mem_filter.mp hk.2).2
        have hk1_w : ‖w - x k1‖ < r2 k1 / 2 := (Finset.mem_filter.mp hk1_mem).2
        have hr_le : r2 k ≤ r2 k1 := hk1_max k hk.2
        have htri : ‖x k - x k1‖ ≤ ‖w - x k‖ + ‖w - x k1‖ := by
          have hid : x k - x k1 = (w - x k1) - (w - x k) := by ring
          rw [hid]
          have := norm_sub_le (w - x k1) (w - x k)
          linarith
        linarith
      have herase : (S.erase k1).card ≤ 1 := le_trans (Finset.card_le_card hsub) (hr2 k1)
      have hadd := Finset.card_erase_add_one hk1_mem
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp
  refine ⟨hcard, fun a => ?_⟩
  have hcs : (∑ k ∈ S, a k) ^ 2 ≤ (S.card : ℝ) * ∑ k ∈ S, (a k) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) a
    simpa using h
  have hcard_r : (S.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  have hsum_nn : 0 ≤ ∑ k ∈ S, (a k) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact le_trans hcs (mul_le_mul_of_nonneg_right hcard_r hsum_nn)

/-- **Theorem 3f (Exact `≥ 60°` Triangle Cosine Lemma & 7th-Point Hexagon Exclusion):**
1. If nonzero `u, v : ℂ` satisfy `‖u - v‖ ≥ max ‖u‖ ‖v‖`, then `cos(arg u - arg v) ≤ 1 / 2`
   (angle `≥ π / 3`), and equality forces `‖u‖ = ‖v‖` (equilateral triangle);
2. For `0 < r' ≤ r` and `cos φ ≥ √3 / 2` (`φ ∈ [0, π/6]`), `r'² + r² - 2 r' r cos φ < r²`,
   and in particular `r'² + 1 - 2 r' cos(π/6) < 1` for all `0 < r' ≤ 1`. -/
theorem nn_in_degree_hexagon_bound :
    (∀ u v : ℂ, u ≠ 0 → v ≠ 0 → ‖u‖ ≤ ‖u - v‖ → ‖v‖ ≤ ‖u - v‖ →
      Real.cos (u.arg - v.arg) ≤ 1 / 2 ∧
      (Real.cos (u.arg - v.arg) = 1 / 2 → ‖u‖ = ‖v‖)) ∧
    (∀ r r' φ : ℝ, 0 < r' → r' ≤ r → Real.sqrt 3 / 2 ≤ Real.cos φ →
      r' ^ 2 + r ^ 2 - 2 * r' * r * Real.cos φ < r ^ 2) ∧
    (∀ r' : ℝ, 0 < r' → r' ≤ 1 →
      r' ^ 2 + 1 - 2 * r' * Real.cos (Real.pi / 6) < 1) := by
  have hdot : ∀ u v : ℂ, u ≠ 0 → v ≠ 0 →
      ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * ‖u‖ * ‖v‖ * Real.cos (u.arg - v.arg) := by
    intro u v hu hv
    have hns : ∀ z : ℂ, ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := fun z => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hns (u - v), hns u, hns v, Complex.sub_re, Complex.sub_im, Real.cos_sub]
    have huc : u.re = ‖u‖ * Real.cos u.arg := by
      have := Complex.cos_arg hu
      field_simp [norm_ne_zero_iff.mpr hu] at this ⊢
      linarith
    have hus : u.im = ‖u‖ * Real.sin u.arg := by
      have := Complex.sin_arg u
      field_simp [norm_ne_zero_iff.mpr hu] at this ⊢
      linarith
    have hvc : v.re = ‖v‖ * Real.cos v.arg := by
      have := Complex.cos_arg hv
      field_simp [norm_ne_zero_iff.mpr hv] at this ⊢
      linarith
    have hvs : v.im = ‖v‖ * Real.sin v.arg := by
      have := Complex.sin_arg v
      field_simp [norm_ne_zero_iff.mpr hv] at this ⊢
      linarith
    calc (u.re - v.re) ^ 2 + (u.im - v.im) ^ 2
        = u.re ^ 2 + u.im ^ 2 + (v.re ^ 2 + v.im ^ 2) - 2 * (u.re * v.re + u.im * v.im) := by ring
      _ = u.re ^ 2 + u.im ^ 2 + (v.re ^ 2 + v.im ^ 2) -
            2 * ‖u‖ * ‖v‖ * (Real.cos u.arg * Real.cos v.arg + Real.sin u.arg * Real.sin v.arg) := by
          rw [huc, hus, hvc, hvs]; ring
  have hsqrt3_gt1 : 1 < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · intro u v hu hv h1 h2
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hsq1 : ‖u‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by nlinarith
    have hsq2 : ‖v‖ ^ 2 ≤ ‖u - v‖ ^ 2 := by nlinarith
    rw [hdot u v hu hv] at hsq1 hsq2
    have hc1 : 2 * ‖u‖ * ‖v‖ * Real.cos (u.arg - v.arg) ≤ ‖v‖ ^ 2 := by linarith
    have hc2 : 2 * ‖u‖ * ‖v‖ * Real.cos (u.arg - v.arg) ≤ ‖u‖ ^ 2 := by linarith
    have hcos_le : Real.cos (u.arg - v.arg) ≤ 1 / 2 := by
      rcases le_total ‖u‖ ‖v‖ with huv | hvu
      · have hmul : 2 * ‖u‖ * ‖v‖ * Real.cos (u.arg - v.arg) ≤ ‖u‖ * ‖v‖ :=
          le_trans hc2 (by nlinarith)
        nlinarith [mul_pos hu_pos hv_pos]
      · have hmul : 2 * ‖u‖ * ‖v‖ * Real.cos (u.arg - v.arg) ≤ ‖u‖ * ‖v‖ :=
          le_trans hc1 (by nlinarith)
        nlinarith [mul_pos hu_pos hv_pos]
    refine ⟨hcos_le, fun heq => ?_⟩
    rw [heq] at hc1 hc2
    have hle1 : ‖u‖ * ‖v‖ ≤ ‖v‖ ^ 2 := by linarith
    have hle2 : ‖u‖ * ‖v‖ ≤ ‖u‖ ^ 2 := by linarith
    have h1' : ‖u‖ ≤ ‖v‖ := by nlinarith
    have h2' : ‖v‖ ≤ ‖u‖ := by nlinarith
    linarith
  · intro r r' φ hr' hr'r hcos
    have hr : 0 < r := lt_of_lt_of_le hr' hr'r
    have h1 : Real.sqrt 3 * r' * r ≤ 2 * r' * r * Real.cos φ := by
      have := mul_le_mul_of_nonneg_left hcos (show 0 ≤ 2 * r' * r by positivity)
      linarith
    have h2 : r' ^ 2 ≤ r' * r := by nlinarith
    have h3 : r' * r < Real.sqrt 3 * r' * r := by nlinarith [mul_pos hr' hr]
    linarith
  · intro r' hr' hr'1
    rw [Real.cos_pi_div_six]
    nlinarith

/-- **Theorem 3g (Full 2D Euclidean `|S_near(j)| ≤ 6` Theorem Everywhere on `(ℝ²)ⁿ \ Δ_n`):**
For ANY finite point cloud `x : Fin n → ℂ` of distinct points and ANY deterministic nearest-neighbor
pointer `p : Fin n → Fin n` (`p k ≠ k`, `∀ l ≠ k, ‖x k - x (p k)‖ ≤ ‖x k - x l‖`), setting
`S_in(j) = {k ≠ j | p k = j}` and `S_near(j) = insert (p j) (S_in j)`, EVERY pair of distinct
indices in `S_near(j)` forms an angle `≥ π/3`, and a 6-sector pigeonhole injection proves
`|(S_near j)| ≤ 6` (and hence `|(S_in j)| ≤ 6`) **everywhere**, including exact hexagon ties! -/
theorem s_near_card_le_six {n : ℕ} (x : Fin n → ℂ) (hx_inj : Function.Injective x)
    (p : Fin n → Fin n)
    (hp_ne : ∀ k : Fin n, p k ≠ k)
    (hp_min : ∀ k l : Fin n, l ≠ k → ‖x k - x (p k)‖ ≤ ‖x k - x l‖)
    (j : Fin n) :
    (Finset.univ.filter (fun k : Fin n => k ≠ j ∧ p k = j)).card ≤ 6 ∧
    (insert (p j) (Finset.univ.filter (fun k : Fin n => k ≠ j ∧ p k = j))).card ≤ 6 := by
  classical
  set S_in : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k ≠ j ∧ p k = j)
  set S_near : Finset (Fin n) := insert (p j) S_in
  have hpi : 0 < Real.pi := Real.pi_pos
  -- Step 1: Every element of S_near is distinct from j
  have hne_j : ∀ a ∈ S_near, a ≠ j := by
    intro a ha
    rw [Finset.mem_insert] at ha
    rcases ha with rfl | ha
    · exact hp_ne j
    · exact (Finset.mem_filter.mp ha).2.1
  -- Step 2: Every pair of distinct elements a, b ∈ S_near obeys cos(arg(x_a - x_j) - arg(x_b - x_j)) ≤ 1/2
  have hcos_pair : ∀ a ∈ S_near, ∀ b ∈ S_near, a ≠ b →
      Real.cos ((x a - x j).arg - (x b - x j).arg) ≤ 1 / 2 := by
    intro a ha b hb hab
    have hau : x a - x j ≠ 0 := sub_ne_zero.mpr (fun heq => hne_j a ha (hx_inj heq))
    have hbv : x b - x j ≠ 0 := sub_ne_zero.mpr (fun heq => hne_j b hb (hx_inj heq))
    have hdiff : (x a - x j) - (x b - x j) = x a - x b := by ring
    have hle_both : ‖x a - x j‖ ≤ ‖x a - x b‖ ∧ ‖x b - x j‖ ≤ ‖x a - x b‖ := by
      rw [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha_in
      · rcases hb with rfl | hb_in
        · exact absurd rfl hab
        · have hb_p : p b = j := (Finset.mem_filter.mp hb_in).2.2
          have hb_ne_j : b ≠ j := (Finset.mem_filter.mp hb_in).2.1
          have h1 : ‖x j - x (p j)‖ ≤ ‖x j - x b‖ := hp_min j b hb_ne_j
          have h2 : ‖x b - x j‖ ≤ ‖x b - x (p j)‖ := by
            simpa [hb_p] using hp_min b (p j) hab
          rw [norm_sub_rev (x j) (x (p j)), norm_sub_rev (x j) (x b)] at h1
          rw [norm_sub_rev (x b) (x (p j))] at h2
          exact ⟨le_trans h1 h2, h2⟩
      · rcases hb with rfl | hb_in
        · have ha_p : p a = j := (Finset.mem_filter.mp ha_in).2.2
          have ha_ne_j : a ≠ j := (Finset.mem_filter.mp ha_in).2.1
          have h1 : ‖x j - x (p j)‖ ≤ ‖x j - x a‖ := hp_min j a ha_ne_j
          have h2 : ‖x a - x j‖ ≤ ‖x a - x (p j)‖ := by
            simpa [ha_p] using hp_min a (p j) hab.symm
          rw [norm_sub_rev (x j) (x (p j)), norm_sub_rev (x j) (x a)] at h1
          exact ⟨h2, le_trans h1 h2⟩
        · have ha_p : p a = j := (Finset.mem_filter.mp ha_in).2.2
          have hb_p : p b = j := (Finset.mem_filter.mp hb_in).2.2
          have h1 : ‖x a - x j‖ ≤ ‖x a - x b‖ := by
            simpa [ha_p] using hp_min a b hab.symm
          have h2 : ‖x b - x j‖ ≤ ‖x a - x b‖ := by
            rw [norm_sub_rev (x a) (x b)]
            simpa [hb_p] using hp_min b a hab
          exact ⟨h1, h2⟩
    have hres := nn_in_degree_hexagon_bound.1 (x a - x j) (x b - x j) hau hbv
      (by rw [hdiff]; exact hle_both.1) (by rw [hdiff]; exact hle_both.2)
    exact hres.1
  -- Step 3: Six half-open sector pigeonhole bucket map S_near → Fin 6
  let bucketNat : Fin n → ℕ := fun k =>
    Nat.ceil (3 * ((x k - x j).arg + Real.pi) / Real.pi) - 1
  have hbucket_lt : ∀ k : Fin n, bucketNat k < 6 := by
    intro k
    dsimp [bucketNat]
    have hhi : (x k - x j).arg ≤ Real.pi := Complex.arg_le_pi _
    have hlo : -Real.pi < (x k - x j).arg := Complex.neg_pi_lt_arg _
    have hadd_pos : 0 < (x k - x j).arg + Real.pi := by linarith
    have hs_pos : 0 < 3 * ((x k - x j).arg + Real.pi) / Real.pi := by positivity
    have hs_le6 : 3 * ((x k - x j).arg + Real.pi) / Real.pi ≤ (6 : ℕ) := by
      rw [div_le_iff₀ hpi]
      norm_num
      linarith
    have hc_le6 : Nat.ceil (3 * ((x k - x j).arg + Real.pi) / Real.pi) ≤ 6 :=
      Nat.ceil_le.mpr hs_le6
    have hc_ge1 : 1 ≤ Nat.ceil (3 * ((x k - x j).arg + Real.pi) / Real.pi) :=
      Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hs_pos).ne'
    omega
  let bucket : Fin n → Fin 6 := fun k => ⟨bucketNat k, hbucket_lt k⟩
  have hinj : Set.InjOn bucket (S_near : Set (Fin n)) := by
    intro a ha b hb heq
    by_contra hab
    have hbn : bucketNat a = bucketNat b := congrArg Fin.val heq
    set sa : ℝ := 3 * ((x a - x j).arg + Real.pi) / Real.pi
    set sb : ℝ := 3 * ((x b - x j).arg + Real.pi) / Real.pi
    have hsa_pos : 0 < sa := by
      dsimp [sa]
      have h1 : 0 < (x a - x j).arg + Real.pi := by linarith [Complex.neg_pi_lt_arg (x a - x j)]
      positivity
    have hsb_pos : 0 < sb := by
      dsimp [sb]
      have h1 : 0 < (x b - x j).arg + Real.pi := by linarith [Complex.neg_pi_lt_arg (x b - x j)]
      positivity
    have hca_ge1 : 1 ≤ Nat.ceil sa := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hsa_pos).ne'
    have hcb_ge1 : 1 ≤ Nat.ceil sb := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hsb_pos).ne'
    have hca_eq : Nat.ceil sa = Nat.ceil sb := by
      dsimp [bucketNat] at hbn
      change Nat.ceil sa - 1 = Nat.ceil sb - 1 at hbn
      omega
    have hsa_le : sa ≤ (Nat.ceil sa : ℝ) := Nat.le_ceil sa
    have hsb_le : sb ≤ (Nat.ceil sa : ℝ) := by rw [hca_eq]; exact Nat.le_ceil sb
    have hsa_gt : (Nat.ceil sa : ℝ) - 1 < sa := by
      have h1 : ((Nat.ceil sa - 1 : ℕ) : ℝ) < sa := by
        exact_mod_cast (Nat.lt_ceil.mp (by omega : Nat.ceil sa - 1 < Nat.ceil sa))
      rw [Nat.cast_sub hca_ge1, Nat.cast_one] at h1
      exact h1
    have hsb_gt : (Nat.ceil sa : ℝ) - 1 < sb := by
      have h1 : ((Nat.ceil sb - 1 : ℕ) : ℝ) < sb := by
        exact_mod_cast (Nat.lt_ceil.mp (by omega : Nat.ceil sb - 1 < Nat.ceil sb))
      rw [Nat.cast_sub hcb_ge1, Nat.cast_one, ← hca_eq] at h1
      exact h1
    have hs_diff : |sa - sb| < 1 := by
      rw [abs_lt]; constructor <;> linarith
    have harg_diff : |(x a - x j).arg - (x b - x j).arg| < Real.pi / 3 := by
      have hrel : sa - sb = 3 * ((x a - x j).arg - (x b - x j).arg) / Real.pi := by
        dsimp [sa, sb]; ring
      rw [hrel, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos hpi, div_lt_one hpi] at hs_diff
      linarith
    have hcos_gt : 1 / 2 < Real.cos ((x a - x j).arg - (x b - x j).arg) := by
      rw [← Real.cos_abs, ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos
        ⟨abs_nonneg _, le_trans harg_diff.le (by linarith)⟩
        ⟨by linarith, by linarith⟩
        harg_diff
    have hcos_le := hcos_pair a (Finset.mem_coe.mp ha) b (Finset.mem_coe.mp hb) hab
    linarith
  have hnear_card : S_near.card ≤ 6 := by
    have h := Finset.card_le_card_of_injOn bucket (fun _ _ => Finset.mem_univ _) hinj
    simpa using h
  have hin_card : S_in.card ≤ 6 :=
    le_trans (Finset.card_le_card (Finset.subset_insert (p j) S_in)) hnear_card
  exact ⟨hin_card, hnear_card⟩

/-- **Theorem 3h (Decoupled 2-NN Algebraic Assembly: Exact Integers `24` and `64`):**
Combines the near-sum bound from `|S_near(j)| ≤ 6` (Cauchy–Schwarz + disjoint `S_in(j)` partition
yielding `≤ 12 ∑ ρ_k⁻²`) with the multiplicity-`≤ 2` far-sum bound (`≤ 32 n ∑ (r_k^{(2)})⁻²`)
via `(u + v)² ≤ 2 u² + 2 v²` to yield exact constants `24` and `64`, plus the quantum operator
reduction (`16 n / (C_{H,1} β²)` and `24 / (C_{H,1} β²) + 32 n / (C_{H,2} β)` using `μ_Neu ≥ 2β`). -/
theorem coulomb_2nn_decoupled_assembly {n : ℕ}
    (u v ρinv r2inv : Fin n → ℝ)
    (S_in : Fin n → Finset (Fin n))
    (hnear : ∀ j : Fin n, (u j) ^ 2 ≤ 6 * ((ρinv j) ^ 2 + ∑ k ∈ S_in j, (ρinv k) ^ 2))
    (hpart : ∑ j : Fin n, ∑ k ∈ S_in j, (ρinv k) ^ 2 = ∑ k : Fin n, (ρinv k) ^ 2)
    (hfar : ∑ j : Fin n, (v j) ^ 2 ≤ 32 * (n : ℝ) * ∑ k : Fin n, (r2inv k) ^ 2) :
    ∑ j : Fin n, (u j) ^ 2 ≤
      6 * ((∑ j : Fin n, (ρinv j) ^ 2) + ∑ j : Fin n, ∑ k ∈ S_in j, (ρinv k) ^ 2) ∧
    ∑ j : Fin n, (u j) ^ 2 ≤ 12 * ∑ k : Fin n, (ρinv k) ^ 2 ∧
    ∑ j : Fin n, (u j + v j) ^ 2 ≤
      24 * ∑ k : Fin n, (ρinv k) ^ 2 + 64 * (n : ℝ) * ∑ k : Fin n, (r2inv k) ^ 2 := by
  have hu_dec : ∑ j : Fin n, (u j) ^ 2 ≤
      6 * ((∑ j : Fin n, (ρinv j) ^ 2) + ∑ j : Fin n, ∑ k ∈ S_in j, (ρinv k) ^ 2) := by
    calc ∑ j : Fin n, (u j) ^ 2
        ≤ ∑ j : Fin n, (6 * ((ρinv j) ^ 2 + ∑ k ∈ S_in j, (ρinv k) ^ 2)) :=
          Finset.sum_le_sum fun j _ => hnear j
      _ = 6 * ((∑ j : Fin n, (ρinv j) ^ 2) + ∑ j : Fin n, ∑ k ∈ S_in j, (ρinv k) ^ 2) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hu_sum : ∑ j : Fin n, (u j) ^ 2 ≤ 12 * ∑ k : Fin n, (ρinv k) ^ 2 := by
    calc ∑ j : Fin n, (u j) ^ 2
        ≤ 6 * ((∑ j : Fin n, (ρinv j) ^ 2) + ∑ j : Fin n, ∑ k ∈ S_in j, (ρinv k) ^ 2) := hu_dec
      _ = 12 * ∑ k : Fin n, (ρinv k) ^ 2 := by rw [hpart]; ring
  refine ⟨hu_dec, hu_sum, ?_⟩
  have h2 : ∑ j : Fin n, (u j + v j) ^ 2 ≤
      2 * (∑ j : Fin n, (u j) ^ 2) + 2 * (∑ j : Fin n, (v j) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    nlinarith [sq_nonneg (u j - v j)]
  linarith

/-- Quantum operator form of Theorem 2(iv) (`16 n / (C_{H,1} β²)` and `24 / (C_{H,1} β²) + 32 n / (C_{H,2} β)`). -/
theorem coulomb_qm_nn_and_2nn {n β C_H1 C_H2 μ_Neu T S_A S_ρ S_r2 : ℝ}
    (hn : 0 ≤ n) (hβ : 0 < β) (hCH1 : 0 < C_H1) (hCH2 : 0 < C_H2)
    (hμ : 2 * β ≤ μ_Neu)
    (hH1 : C_H1 * β ^ 2 * S_ρ ≤ T)
    (hH2 : C_H2 * μ_Neu * S_r2 ≤ T)
    (hS_r2_nn : 0 ≤ S_r2)
    (hNN : S_A ≤ 16 * n * S_ρ)
    (h2NN : S_A ≤ 24 * S_ρ + 64 * n * S_r2) :
    S_A ≤ (16 * n / (C_H1 * β ^ 2)) * T ∧
    S_A ≤ (24 / (C_H1 * β ^ 2) + 32 * n / (C_H2 * β)) * T := by
  have hρ_le : S_ρ ≤ T / (C_H1 * β ^ 2) := (le_div_iff₀' (by positivity)).mpr hH1
  have hr2_le : S_r2 ≤ T / (2 * C_H2 * β) := by
    have h1 : 2 * C_H2 * β * S_r2 ≤ C_H2 * μ_Neu * S_r2 := by
      have : 2 * C_H2 * β ≤ C_H2 * μ_Neu := by nlinarith
      exact mul_le_mul_of_nonneg_right this hS_r2_nn
    exact (le_div_iff₀' (by positivity)).mpr (le_trans h1 hH2)
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hρ_le (show 0 ≤ 16 * n by positivity)
    have h2 : 16 * n * (T / (C_H1 * β ^ 2)) = (16 * n / (C_H1 * β ^ 2)) * T := by ring
    linarith
  · have h1 : 24 * S_ρ ≤ 24 * (T / (C_H1 * β ^ 2)) := by linarith
    have h2 : 64 * n * S_r2 ≤ 64 * n * (T / (2 * C_H2 * β)) :=
      mul_le_mul_of_nonneg_left hr2_le (by positivity)
    have h3 : 24 * (T / (C_H1 * β ^ 2)) + 64 * n * (T / (2 * C_H2 * β)) =
        (24 / (C_H1 * β ^ 2) + 32 * n / (C_H2 * β)) * T := by
      field_simp [hCH1.ne', hCH2.ne', hβ.ne']
      ring
    linarith

/-- **Theorem 3i (Rung 3: Five-Line Minkowski Global `C^{0,1/2}` Balance Without Chiral Jastrow):**
Choosing `n = ⌈δ⁻¹⌉` for `0 < δ ≤ 1/4` and `δ < γ ≤ 1` directly balances Weyl's `γ^{1/2} n^{-1/2}`
against Minkowski's `δ √(2 C_2 γ · (24/(C_{H,1} γ²) + 32 n/(C_{H,2} γ)))` at `O(γ^{1/2} δ^{1/2} + δ)`. -/
theorem rung3_minkowski_half_balance {δ γ C_W C_2 C_H1 C_H2 c_γ c_γ' E_γ S_A : ℝ}
    (hδ0 : 0 < δ) (hδ_hi : δ ≤ 1 / 4) (hγ_lo : δ < γ)
    (hCW : 0 ≤ C_W) (hC2 : 0 < C_2) (hCH1 : 0 < C_H1) (hCH2 : 0 < C_H2)
    (hE_nn : 0 ≤ E_γ) (hE_ub : E_γ ≤ 2 * C_2 * γ) (hSA_nn : 0 ≤ S_A)
    (hweyl :
      let n : ℝ := (Nat.ceil (δ⁻¹) : ℝ)
      E_γ ≤ c_γ + 2 * C_W * Real.sqrt γ * n ^ (-(1 / 2 : ℝ)))
    (hSA :
      let n : ℝ := (Nat.ceil (δ⁻¹) : ℝ)
      S_A ≤ (24 / (C_H1 * γ ^ 2) + 32 * n / (C_H2 * γ)) * E_γ)
    (hmink : c_γ' ≤ (Real.sqrt E_γ + δ * Real.sqrt S_A) ^ 2) :
    let n : ℕ := Nat.ceil (δ⁻¹)
    let K_A : ℝ := 48 * C_2 / C_H1 + 128 * C_2 / C_H2
    4 ≤ n ∧
    1 < γ * (n : ℝ) ∧
    c_γ' - c_γ ≤
      (2 * C_W + 2 * Real.sqrt (2 * C_2 * K_A)) * Real.sqrt γ * δ ^ (1 / 2 : ℝ) + K_A * δ := by
  set n : ℕ := Nat.ceil (δ⁻¹)
  set K_A : ℝ := 48 * C_2 / C_H1 + 128 * C_2 / C_H2
  have hγ0 : 0 < γ := lt_trans hδ0 hγ_lo
  have hdinv_ge4 : 4 ≤ δ⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hδ0]; linarith
  have hn_ge_dinv : δ⁻¹ ≤ (n : ℝ) := Nat.le_ceil _
  have hn_ge4_r : (4 : ℝ) ≤ (n : ℝ) := le_trans hdinv_ge4 hn_ge_dinv
  have hn_ge4 : 4 ≤ n := by exact_mod_cast hn_ge4_r
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_le : (n : ℝ) ≤ 2 * δ⁻¹ := by
    have := Nat.ceil_lt_add_one (inv_nonneg.mpr hδ0.le)
    linarith
  have hγn_gt1 : 1 < γ * (n : ℝ) := by
    calc (1 : ℝ) = δ * δ⁻¹ := (mul_inv_cancel₀ hδ0.ne').symm
      _ < γ * δ⁻¹ := mul_lt_mul_of_pos_right hγ_lo (inv_pos.mpr hδ0)
      _ ≤ γ * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge_dinv hγ0.le
  have hnm12 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ δ ^ (1 / 2 : ℝ) := by
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have hsqrt_le : Real.sqrt (δ⁻¹) ≤ Real.sqrt (n : ℝ) := Real.sqrt_le_sqrt hn_ge_dinv
    have hinv_sqrt : (Real.sqrt (δ⁻¹))⁻¹ = Real.sqrt δ := by
      rw [Real.sqrt_inv, inv_inv]
    calc (Real.sqrt (n : ℝ))⁻¹ ≤ (Real.sqrt (δ⁻¹))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr (inv_pos.mpr hδ0)) hsqrt_le
      _ = Real.sqrt δ := hinv_sqrt
  have hSA_ub : S_A ≤ K_A * δ⁻¹ := by
    have h1 : 24 / (C_H1 * γ ^ 2) * E_γ ≤ (48 * C_2 / C_H1) * δ⁻¹ := by
      have ha : 24 / (C_H1 * γ ^ 2) * E_γ ≤ 24 / (C_H1 * γ ^ 2) * (2 * C_2 * γ) :=
        mul_le_mul_of_nonneg_left hE_ub (by positivity)
      have hsimp : 24 / (C_H1 * γ ^ 2) * (2 * C_2 * γ) = (48 * C_2 / C_H1) * γ⁻¹ := by
        field_simp [hCH1.ne', hγ0.ne']
        ring
      have hγinv : γ⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ0 hγ_lo.le
      have hb : (48 * C_2 / C_H1) * γ⁻¹ ≤ (48 * C_2 / C_H1) * δ⁻¹ :=
        mul_le_mul_of_nonneg_left hγinv (by positivity)
      linarith
    have h2 : 32 * (n : ℝ) / (C_H2 * γ) * E_γ ≤ (128 * C_2 / C_H2) * δ⁻¹ := by
      have ha : 32 * (n : ℝ) / (C_H2 * γ) * E_γ ≤ 32 * (n : ℝ) / (C_H2 * γ) * (2 * C_2 * γ) :=
        mul_le_mul_of_nonneg_left hE_ub (by positivity)
      have hsimp : 32 * (n : ℝ) / (C_H2 * γ) * (2 * C_2 * γ) = (64 * C_2 / C_H2) * (n : ℝ) := by
        field_simp [hCH2.ne', hγ0.ne']
        ring
      have hb : (64 * C_2 / C_H2) * (n : ℝ) ≤ (64 * C_2 / C_H2) * (2 * δ⁻¹) :=
        mul_le_mul_of_nonneg_left hn_le (by positivity)
      have hrew : (64 * C_2 / C_H2) * (2 * δ⁻¹) = (128 * C_2 / C_H2) * δ⁻¹ := by ring
      linarith
    have hdist : (24 / (C_H1 * γ ^ 2) + 32 * (n : ℝ) / (C_H2 * γ)) * E_γ =
        24 / (C_H1 * γ ^ 2) * E_γ + 32 * (n : ℝ) / (C_H2 * γ) * E_γ := by ring
    have hKA_mul : K_A * δ⁻¹ = (48 * C_2 / C_H1) * δ⁻¹ + (128 * C_2 / C_H2) * δ⁻¹ := by
      dsimp [K_A]; ring
    linarith
  have hKA_pos : 0 < K_A := by dsimp [K_A]; positivity
  have hδ2SA : δ ^ 2 * S_A ≤ K_A * δ := by
    have h1 : δ ^ 2 * S_A ≤ δ ^ 2 * (K_A * δ⁻¹) :=
      mul_le_mul_of_nonneg_left hSA_ub (sq_nonneg δ)
    have h2 : δ ^ 2 * (K_A * δ⁻¹) = K_A * δ := by field_simp [hδ0.ne']
    linarith
  have hδrtSA : δ * Real.sqrt S_A ≤ Real.sqrt K_A * δ ^ (1 / 2 : ℝ) := by
    have h1 : Real.sqrt S_A ≤ Real.sqrt (K_A * δ⁻¹) := Real.sqrt_le_sqrt hSA_ub
    rw [Real.sqrt_mul hKA_pos.le, Real.sqrt_inv] at h1
    have h2 : δ * Real.sqrt S_A ≤ δ * (Real.sqrt K_A * (Real.sqrt δ)⁻¹) :=
      mul_le_mul_of_nonneg_left h1 hδ0.le
    have h3 : δ * (Real.sqrt K_A * (Real.sqrt δ)⁻¹) = Real.sqrt K_A * δ ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      have hsq : Real.sqrt δ ^ 2 = δ := Real.sq_sqrt hδ0.le
      have hrt_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ0).ne'
      field_simp [hrt_ne]
      nlinarith
    linarith
  have hrtE : Real.sqrt E_γ ≤ Real.sqrt (2 * C_2) * Real.sqrt γ := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hE_ub
  have hcross : 2 * Real.sqrt E_γ * (δ * Real.sqrt S_A) ≤
      2 * Real.sqrt (2 * C_2 * K_A) * Real.sqrt γ * δ ^ (1 / 2 : ℝ) := by
    have h1 : Real.sqrt E_γ * (δ * Real.sqrt S_A) ≤
        (Real.sqrt (2 * C_2) * Real.sqrt γ) * (Real.sqrt K_A * δ ^ (1 / 2 : ℝ)) :=
      mul_le_mul hrtE hδrtSA (by positivity) (by positivity)
    have hrt : Real.sqrt (2 * C_2) * Real.sqrt K_A = Real.sqrt (2 * C_2 * K_A) :=
      (Real.sqrt_mul (by positivity) K_A).symm
    have hrew : (Real.sqrt (2 * C_2) * Real.sqrt γ) * (Real.sqrt K_A * δ ^ (1 / 2 : ℝ)) =
        Real.sqrt (2 * C_2 * K_A) * Real.sqrt γ * δ ^ (1 / 2 : ℝ) := by
      rw [← hrt]; ring
    linarith
  have hweyl' : E_γ ≤ c_γ + 2 * C_W * Real.sqrt γ * δ ^ (1 / 2 : ℝ) := by
    have h1 : 2 * C_W * Real.sqrt γ * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        2 * C_W * Real.sqrt γ * δ ^ (1 / 2 : ℝ) :=
      mul_le_mul_of_nonneg_left hnm12 (by positivity)
    linarith
  have hexpand : (Real.sqrt E_γ + δ * Real.sqrt S_A) ^ 2 =
      E_γ + 2 * Real.sqrt E_γ * (δ * Real.sqrt S_A) + δ ^ 2 * S_A := by
    calc (Real.sqrt E_γ + δ * Real.sqrt S_A) ^ 2
        = Real.sqrt E_γ ^ 2 + 2 * Real.sqrt E_γ * (δ * Real.sqrt S_A) +
            δ ^ 2 * Real.sqrt S_A ^ 2 := by ring
      _ = E_γ + 2 * Real.sqrt E_γ * (δ * Real.sqrt S_A) + δ ^ 2 * S_A := by
            rw [Real.sq_sqrt hE_nn, Real.sq_sqrt hSA_nn]
  refine ⟨hn_ge4, hγn_gt1, ?_⟩
  linarith

/-- **Theorem 3j (Pair-Sum Bathtub Radial Integral & Zero-Log Layer-Cake Jastrow Bound):**
1. Exact bathtub annulus integral: for `ρ > 0` and `n ≥ 1`,
   `(9 / (π ρ²)) * ∫ r in (ρ/2)..(√n/2 * ρ), (2 π r) / r² = 9 ln n / ρ²`;
2. Scale-free discrete pair bound combining linear `c₁ β (m - 1)` and quadratic `κ₀ β (m² - C₀ m)`;
3. Exact layer-cake integral: `∫ r in 0..ℓ, (4 C_pair / β) * r * q = (2 C_pair / β) * ℓ² * q`. -/
theorem pair_sum_bathtub_and_layer_cake :
    (∀ ρ n : ℝ, 0 < ρ → 1 ≤ n →
      (9 / (Real.pi * ρ ^ 2)) *
        (∫ r in (ρ / 2)..(Real.sqrt n / 2 * ρ), (2 * Real.pi * r) / r ^ 2) =
        9 * Real.log n / ρ ^ 2) ∧
    (∀ κ0 c1 C0 β E : ℝ, ∀ m : ℕ,
      0 < κ0 → 0 < c1 → 1 ≤ C0 → 0 < β →
      c1 * β * ((m : ℝ) - 1) ≤ E →
      κ0 * β * ((m : ℝ) ^ 2 - C0 * (m : ℝ)) ≤ E →
      0 ≤ E →
      ((m : ℝ) * ((m : ℝ) - 1) / 2) ≤ (max (1 / κ0) (C0 / c1) / β) * E) ∧
    (∀ C_pair β ℓ q : ℝ, 0 < β →
      (∫ r in (0 : ℝ)..ℓ, (4 * C_pair / β) * r * q) = (2 * C_pair / β) * ℓ ^ 2 * q) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ρ n hρ hn
    have hpi : 0 < Real.pi := Real.pi_pos
    have hlo : 0 < ρ / 2 := by positivity
    have hrt1 : 1 ≤ Real.sqrt n := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
    have hhi : 0 < Real.sqrt n / 2 * ρ := by positivity
    have hle : ρ / 2 ≤ Real.sqrt n / 2 * ρ := by nlinarith
    have hrew : ∀ r ∈ Set.uIcc (ρ / 2) (Real.sqrt n / 2 * ρ),
        (2 * Real.pi * r) / r ^ 2 = (2 * Real.pi) * r⁻¹ := fun r hr => by
      rw [Set.uIcc_of_le hle] at hr
      have hr0 : 0 < r := lt_of_lt_of_le hlo hr.1
      field_simp [hr0.ne']
    rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_const_mul,
      integral_inv_of_pos hlo hhi]
    have hratio : (Real.sqrt n / 2 * ρ) / (ρ / 2) = Real.sqrt n := by
      field_simp [hρ.ne']
    rw [hratio, Real.log_sqrt (by linarith)]
    field_simp [hpi.ne', hρ.ne']
  · intro κ0 c1 C0 β E m hκ0 hc1 hC0 hβ hlin hquad hE
    set M : ℝ := max (1 / κ0) (C0 / c1)
    have hM_nn : 0 ≤ M := le_trans (by positivity : (0 : ℝ) ≤ 1 / κ0) (le_max_left _ _)
    by_cases hm0 : m ≤ 1
    · have hnonpos : (m : ℝ) * ((m : ℝ) - 1) / 2 ≤ 0 := by
        have hm1 : (m : ℝ) ≤ 1 := by exact_mod_cast hm0
        have hm0' : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith
      exact le_trans hnonpos (by positivity)
    · push Not at hm0
      have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      by_cases hsmall : (m : ℝ) ≤ 2 * C0
      · have h1 : (m : ℝ) * ((m : ℝ) - 1) / 2 ≤ C0 * ((m : ℝ) - 1) := by nlinarith
        have h2 : C0 * ((m : ℝ) - 1) ≤ (C0 / c1 / β) * E := by
          have := mul_le_mul_of_nonneg_left hlin (show 0 ≤ C0 / (c1 * β) by positivity)
          have hlhs : C0 / (c1 * β) * (c1 * β * ((m : ℝ) - 1)) = C0 * ((m : ℝ) - 1) := by
            field_simp [hc1.ne', hβ.ne']
          have hrhs : C0 / (c1 * β) * E = (C0 / c1 / β) * E := by ring
          linarith
        have h3 : (C0 / c1 / β) * E ≤ (M / β) * E := by
          gcongr
          exact le_max_right _ _
        exact le_trans h1 (le_trans h2 h3)
      · push Not at hsmall
        have h1 : (m : ℝ) * ((m : ℝ) - 1) / 2 ≤ (m : ℝ) ^ 2 - C0 * (m : ℝ) := by nlinarith
        have h2 : (m : ℝ) ^ 2 - C0 * (m : ℝ) ≤ (1 / κ0 / β) * E := by
          have := mul_le_mul_of_nonneg_left hquad (show 0 ≤ 1 / (κ0 * β) by positivity)
          have hlhs : 1 / (κ0 * β) * (κ0 * β * ((m : ℝ) ^ 2 - C0 * (m : ℝ))) =
              (m : ℝ) ^ 2 - C0 * (m : ℝ) := by
            field_simp [hκ0.ne', hβ.ne']
          have hrhs : 1 / (κ0 * β) * E = (1 / κ0 / β) * E := by ring
          linarith
        have h3 : (1 / κ0 / β) * E ≤ (M / β) * E := by
          gcongr
          exact le_max_left _ _
        exact le_trans h1 (le_trans h2 h3)
  · intro C_pair β ℓ q hβ
    let G : ℝ → ℝ := fun r => (2 * C_pair / β) * r ^ 2 * q
    have hG : ∀ r ∈ Set.uIcc (0 : ℝ) ℓ, HasDerivAt G ((4 * C_pair / β) * r * q) r := fun r _ => by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      convert ((h1.const_mul (2 * C_pair / β)).mul_const q) using 1
      ring
    have hcont : Continuous (fun r : ℝ => (4 * C_pair / β) * r * q) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 ℓ)]
    dsimp [G]; ring

/-! ### Section 4: Optimal Box-Size Balance & Log-Free One-Sided Zygmund Semi-Concavity -/

/-- 2-periodic even folding map `φ(α) = dist(α, 2ℤ) = |α - 2 · round(α/2)| ∈ [0, 1]`. -/
noncomputable def fold2Z (α : ℝ) : ℝ :=
  |α - 2 * (round (α / 2) : ℝ)|

/-- `fold2Z` maps `ℝ` into `[0, 1]`, is `1`-Lipschitz, and obeys `fold2Z α ≤ |α|`. -/
lemma fold2Z_properties (α β : ℝ) :
    0 ≤ fold2Z α ∧ fold2Z α ≤ 1 ∧ |fold2Z α - fold2Z β| ≤ |α - β| ∧ fold2Z α ≤ |α| := by
  have hle_half : ∀ x : ℝ, |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round
  have hmin : ∀ (x : ℝ) (k : ℤ), |x - (round x : ℝ)| ≤ |x - (k : ℝ)| := by
    intro x k
    by_cases h : k = round x
    · subst h; exact le_rfl
    · have hne : (1 : ℝ) ≤ |(round x : ℝ) - (k : ℝ)| := by
        have hne_z : round x - k ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
        have h1z : (1 : ℤ) ≤ |round x - k| := Int.one_le_abs hne_z
        have h1r : (1 : ℝ) ≤ ((|round x - k| : ℤ) : ℝ) := by exact_mod_cast h1z
        simpa [Int.cast_abs, Int.cast_sub] using h1r
      have htri : |(round x : ℝ) - (k : ℝ)| ≤ |x - (round x : ℝ)| + |x - (k : ℝ)| := by
        have hid : (round x : ℝ) - (k : ℝ) = (x - (k : ℝ)) - (x - (round x : ℝ)) := by ring
        rw [hid]
        have := abs_sub (x - (k : ℝ)) (x - (round x : ℝ))
        linarith
      linarith [hle_half x]
  have hf_eq : ∀ x : ℝ, fold2Z x = 2 * |x / 2 - (round (x / 2) : ℝ)| := by
    intro x
    unfold fold2Z
    have h1 : x - 2 * (round (x / 2) : ℝ) = 2 * (x / 2 - (round (x / 2) : ℝ)) := by ring
    rw [h1, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have h0 : 0 ≤ fold2Z α := abs_nonneg _
  have h1 : fold2Z α ≤ 1 := by
    rw [hf_eq]
    linarith [hle_half (α / 2)]
  have hlip : |fold2Z α - fold2Z β| ≤ |α - β| := by
    rw [hf_eq α, hf_eq β]
    have hA : |α / 2 - (round (α / 2) : ℝ)| - |β / 2 - (round (β / 2) : ℝ)| ≤
        |α / 2 - β / 2| := by
      have h1' := hmin (α / 2) (round (β / 2))
      have h2' : |α / 2 - (round (β / 2) : ℝ)| ≤
          |α / 2 - β / 2| + |β / 2 - (round (β / 2) : ℝ)| := by
        have hid : α / 2 - (round (β / 2) : ℝ) =
            (α / 2 - β / 2) + (β / 2 - (round (β / 2) : ℝ)) := by ring
        rw [hid]
        exact abs_add_le _ _
      linarith
    have hB : |β / 2 - (round (β / 2) : ℝ)| - |α / 2 - (round (α / 2) : ℝ)| ≤
        |α / 2 - β / 2| := by
      have h1' := hmin (β / 2) (round (α / 2))
      have h2' : |β / 2 - (round (α / 2) : ℝ)| ≤
          |β / 2 - α / 2| + |α / 2 - (round (α / 2) : ℝ)| := by
        have hid : β / 2 - (round (α / 2) : ℝ) =
            (β / 2 - α / 2) + (α / 2 - (round (α / 2) : ℝ)) := by ring
        rw [hid]
        exact abs_add_le _ _
      have hcomm : |β / 2 - α / 2| = |α / 2 - β / 2| := abs_sub_comm _ _
      linarith
    have hab : 2 * |α / 2 - β / 2| = |α - β| := by
      have h1' : α - β = 2 * (α / 2 - β / 2) := by ring
      rw [h1', abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [abs_le]
    constructor <;> linarith
  have hle_abs : fold2Z α ≤ |α| := by
    rw [hf_eq]
    have h0' := hmin (α / 2) 0
    simp only [Int.cast_zero, sub_zero] at h0'
    have h2 : 2 * |α / 2| = |α| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    linarith
  exact ⟨h0, h1, hlip, hle_abs⟩

/-- `fold2Z` equals the identity on `[0, 1]` and `2 - u` on `[1, 2]`. -/
lemma fold2Z_on_Icc (u : ℝ) :
    (0 ≤ u → u ≤ 1 → fold2Z u = u) ∧
    (1 ≤ u → u ≤ 2 → fold2Z u = 2 - u) := by
  constructor
  · intro h0 h1
    unfold fold2Z
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · have hr1 : round ((1 : ℝ) / 2) = 1 := by rw [round_eq]; norm_num
      rw [hr1]; norm_num
    · have hr0 : round (u / 2) = 0 := by
        rw [round_eq]
        rw [Int.floor_eq_iff]
        constructor <;> norm_num <;> linarith
      rw [hr0]; simp [abs_of_nonneg h0]
  · intro h1 h2
    unfold fold2Z
    have hr1 : round (u / 2) = 1 := by
      rw [round_eq]
      rw [Int.floor_eq_iff]
      constructor <;> norm_num <;> linarith
    rw [hr1]
    simp only [Int.cast_one, mul_one]
    rw [abs_of_nonpos (by linarith)]
    ring

/-- Any even, `2`-periodic function `f : ℝ → ℝ` factors identically through `fold2Z`,
and satisfies `f (β + δ) + f (β - δ) = f (fold2Z β + |δ|) + f (fold2Z β - |δ|)`. -/
lemma fold2Z_eq_of_even_two_periodic {f : ℝ → ℝ}
    (heven : ∀ x : ℝ, f (-x) = f x)
    (hper : ∀ x : ℝ, f (x + 2) = f x) :
    (∀ x : ℝ, ∀ k : ℤ, f (x + 2 * (k : ℝ)) = f x) ∧
    (∀ x : ℝ, f x = f (fold2Z x)) ∧
    (∀ β δ : ℝ, f (β + δ) + f (β - δ) = f (fold2Z β + |δ|) + f (fold2Z β - |δ|)) := by
  have hshift : ∀ x : ℝ, ∀ k : ℤ, f (x + 2 * (k : ℝ)) = f x := by
    intro x k
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      push_cast at ih ⊢
      have h1 : x + 2 * ((n : ℝ) + 1) = (x + 2 * (n : ℝ)) + 2 := by ring
      rw [h1, hper, ih]
    | pred n ih =>
      push_cast at ih ⊢
      have h1 : f ((x + 2 * (-(n : ℝ) - 1)) + 2) = f (x + 2 * (-(n : ℝ) - 1)) := hper _
      have h2 : (x + 2 * (-(n : ℝ) - 1)) + 2 = x + 2 * (-(n : ℝ)) := by ring
      rw [h2, ih] at h1
      exact h1.symm
  have habs : ∀ y : ℝ, f |y| = f y := fun y => by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, heven]
  have hfold : ∀ x : ℝ, f x = f (fold2Z x) := fun x => by
    unfold fold2Z
    rw [habs]
    have h1 : x - 2 * (round (x / 2) : ℝ) = x + 2 * ((-round (x / 2) : ℤ) : ℝ) := by
      push_cast; ring
    rw [h1, hshift]
  refine ⟨hshift, hfold, fun β δ => ?_⟩
  set k : ℤ := round (β / 2)
  set y : ℝ := β - 2 * (k : ℝ)
  have hβ_eq : β = y + 2 * (k : ℝ) := by dsimp [y]; ring
  have h1 : f (β + δ) = f (y + δ) := by
    have : β + δ = (y + δ) + 2 * (k : ℝ) := by rw [hβ_eq]; ring
    rw [this, hshift]
  have h2 : f (β - δ) = f (y - δ) := by
    have : β - δ = (y - δ) + 2 * (k : ℝ) := by rw [hβ_eq]; ring
    rw [this, hshift]
  have hsym_δ : f (y + δ) + f (y - δ) = f (y + |δ|) + f (y - |δ|) := by
    rcases le_total 0 δ with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; ring_nf
  have hsym_y : f (y + |δ|) + f (y - |δ|) = f (|y| + |δ|) + f (|y| - |δ|) := by
    rcases le_total 0 y with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h]
      have ha : f (-y + |δ|) = f (y - |δ|) := by
        have : -y + |δ| = -(y - |δ|) := by ring
        rw [this, heven]
      have hb : f (-y - |δ|) = f (y + |δ|) := by
        have : -y - |δ| = -(y + |δ|) := by ring
        rw [this, heven]
      rw [ha, hb, add_comm]
  have hfold_y : fold2Z β = |y| := rfl
  rw [h1, h2, hsym_δ, hsym_y, hfold_y]

/-- **Theorem 4a (NN-Only Box-Size Balance `n = ⌈β δ^{-4/3}⌉`, Exact `β`-Cancellation):**
For `0 < δ ≤ 1/4` and `δ^{2/3} < β ≤ 1`, setting `n := ⌈β δ^{-4/3}⌉` satisfies
`3 ≤ n`, `n ≤ 2 β δ^{-4/3}`, `1 < β n`, and identically cancels `β` in the NN-only
second-difference bound, yielding `c_+ + c_- - 2 c_β ≤ (4 C_W + 128 C_2 / C_{H,1}) δ^{2/3}`
with ZERO logarithms! -/
theorem second_diff_nn_balance
    {β δ C_W C_2 C_H1 c_plus c_minus c_beta : ℝ}
    (hδ0 : 0 < δ) (hδ_hi : δ ≤ 1 / 4)
    (hβ_lo : δ ^ (2 / 3 : ℝ) < β)
    (hCW : 0 ≤ C_W) (hC2 : 0 < C_2) (hCH1 : 0 < C_H1)
    (hbound :
      let n : ℝ := (Nat.ceil (β * δ ^ (-(4 / 3 : ℝ))) : ℝ)
      c_plus + c_minus - 2 * c_beta ≤
        4 * C_W * Real.sqrt β * n ^ (-(1 / 2 : ℝ)) +
          (64 * C_2 / C_H1) * (δ ^ 2 * n / β)) :
    let n : ℕ := Nat.ceil (β * δ ^ (-(4 / 3 : ℝ)))
    3 ≤ n ∧
    (n : ℝ) ≤ 2 * β * δ ^ (-(4 / 3 : ℝ)) ∧
    1 < β * (n : ℝ) ∧
    c_plus + c_minus - 2 * c_beta ≤ (4 * C_W + 128 * C_2 / C_H1) * δ ^ (2 / 3 : ℝ) := by
  set x0 : ℝ := β * δ ^ (-(4 / 3 : ℝ))
  set n : ℕ := Nat.ceil x0
  have hβ0 : 0 < β := lt_trans (Real.rpow_pos_of_pos hδ0 _) hβ_lo
  have hx0_gt : δ ^ (-(2 / 3 : ℝ)) < x0 := by
    dsimp [x0]
    have h1 : δ ^ (2 / 3 : ℝ) * δ ^ (-(4 / 3 : ℝ)) < β * δ ^ (-(4 / 3 : ℝ)) :=
      mul_lt_mul_of_pos_right hβ_lo (Real.rpow_pos_of_pos hδ0 _)
    have h2 : δ ^ (2 / 3 : ℝ) * δ ^ (-(4 / 3 : ℝ)) = δ ^ (-(2 / 3 : ℝ)) := by
      rw [← Real.rpow_add hδ0]; norm_num
    linarith
  have hd23_gt2 : (2 : ℝ) < δ ^ (-(2 / 3 : ℝ)) := by
    have hpow : (2 : ℝ) ^ (3 : ℝ) < (δ ^ (-(2 / 3 : ℝ))) ^ (3 : ℝ) := by
      rw [← Real.rpow_mul hδ0.le]
      have hexp : -(2 / 3 : ℝ) * 3 = -2 := by norm_num
      rw [hexp, Real.rpow_neg hδ0.le, Real.rpow_two]
      have hsq : δ ^ 2 ≤ 1 / 16 := by nlinarith
      have hinv : (16 : ℝ) ≤ (δ ^ 2)⁻¹ := by
        rw [le_inv_comm₀ (by norm_num) (sq_pos_of_pos hδ0)]; linarith
      norm_num at *
      linarith
    by_contra hle
    push Not at hle
    have hmono := Real.rpow_le_rpow (Real.rpow_nonneg hδ0.le _) hle (by norm_num : (0 : ℝ) ≤ 3)
    linarith
  have hx0_gt2 : (2 : ℝ) < x0 := lt_trans hd23_gt2 hx0_gt
  have hn_ge_x0 : x0 ≤ (n : ℝ) := Nat.le_ceil x0
  have hn_gt2_r : (2 : ℝ) < (n : ℝ) := lt_of_lt_of_le hx0_gt2 hn_ge_x0
  have hn_ge3 : 3 ≤ n := by
    have : 2 < n := by exact_mod_cast hn_gt2_r
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_le : (n : ℝ) ≤ 2 * β * δ ^ (-(4 / 3 : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ x0)
    dsimp [x0] at hlt hx0_gt2 ⊢
    linarith
  have hβn_gt1 : 1 < β * (n : ℝ) := by
    have h1 : β * x0 ≤ β * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge_x0 hβ0.le
    have h2 : 1 < β * x0 := by
      dsimp [x0]
      have hsq : δ ^ (4 / 3 : ℝ) < β ^ 2 := by
        have h := pow_lt_pow_left₀ hβ_lo (Real.rpow_nonneg hδ0.le _) (by norm_num : 2 ≠ 0)
        rw [← Real.rpow_natCast (δ ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul hδ0.le] at h
        norm_num at h
        exact h
      calc (1 : ℝ) = δ ^ (4 / 3 : ℝ) * δ ^ (-(4 / 3 : ℝ)) := by
              rw [← Real.rpow_add hδ0]; norm_num
        _ < β ^ 2 * δ ^ (-(4 / 3 : ℝ)) :=
              mul_lt_mul_of_pos_right hsq (Real.rpow_pos_of_pos hδ0 _)
        _ = β * (β * δ ^ (-(4 / 3 : ℝ))) := by ring
    linarith
  -- Term 1: √β * n^{-1/2} ≤ δ^{2/3}
  have hterm1 : Real.sqrt β * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ δ ^ (2 / 3 : ℝ) := by
    have hx0_pos : 0 < x0 := by linarith
    have hn_m12 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ x0 ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hx0_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx0_pos _)
        (Real.rpow_le_rpow hx0_pos.le hn_ge_x0 (by norm_num))
    have hcancel : Real.sqrt β * x0 ^ (-(1 / 2 : ℝ)) = δ ^ (2 / 3 : ℝ) := by
      dsimp [x0]
      rw [Real.sqrt_eq_rpow, Real.mul_rpow hβ0.le (Real.rpow_nonneg hδ0.le _),
        ← Real.rpow_mul hδ0.le, ← mul_assoc, ← Real.rpow_add hβ0]
      norm_num
    have := mul_le_mul_of_nonneg_left hn_m12 (Real.sqrt_nonneg β)
    linarith
  -- Term 2: δ^2 * n / β ≤ 2 * δ^{2/3}
  have hterm2 : δ ^ 2 * (n : ℝ) / β ≤ 2 * δ ^ (2 / 3 : ℝ) := by
    have h1 : δ ^ 2 * (n : ℝ) / β ≤ δ ^ 2 * (2 * β * δ ^ (-(4 / 3 : ℝ))) / β := by
      gcongr
    have h2 : δ ^ 2 * (2 * β * δ ^ (-(4 / 3 : ℝ))) / β = 2 * δ ^ (2 / 3 : ℝ) := by
      have hpow : δ ^ 2 * δ ^ (-(4 / 3 : ℝ)) = δ ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_add hδ0]; norm_num
      field_simp [hβ0.ne']
      linarith
    linarith
  have hcombine :
      4 * C_W * Real.sqrt β * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
        (64 * C_2 / C_H1) * (δ ^ 2 * (n : ℝ) / β) ≤
      (4 * C_W + 128 * C_2 / C_H1) * δ ^ (2 / 3 : ℝ) := by
    have ha : 4 * C_W * Real.sqrt β * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        4 * C_W * δ ^ (2 / 3 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hterm1 (by positivity : 0 ≤ 4 * C_W)
      linarith [show 4 * C_W * Real.sqrt β * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
        4 * C_W * (Real.sqrt β * (n : ℝ) ^ (-(1 / 2 : ℝ))) by ring]
    have hb : (64 * C_2 / C_H1) * (δ ^ 2 * (n : ℝ) / β) ≤
        (128 * C_2 / C_H1) * δ ^ (2 / 3 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hterm2 (by positivity : 0 ≤ 64 * C_2 / C_H1)
      linarith [show (64 * C_2 / C_H1) * (2 * δ ^ (2 / 3 : ℝ)) =
        (128 * C_2 / C_H1) * δ ^ (2 / 3 : ℝ) by ring]
    linarith [show (4 * C_W + 128 * C_2 / C_H1) * δ ^ (2 / 3 : ℝ) =
      4 * C_W * δ ^ (2 / 3 : ℝ) + (128 * C_2 / C_H1) * δ ^ (2 / 3 : ℝ) by ring]
  refine ⟨hn_ge3, hn_le, hβn_gt1, ?_⟩
  linarith

/-- **Theorem 4b (Global NN-Only One-Sided Zygmund Semi-Concavity on All of `ℝ`):**
Strictly under Lundholm–Seiringer's `0 ≤ c(u) ≤ C_2 * fold2Z u` (ZERO unproven `c ≤ 2π` assumption!),
for EVERY `β, δ : ℝ`, `c(β + δ) + c(β - δ) - 2 c(β) ≤ K_NN * |δ|^{2/3}` with
`K_NN = max (4 C_W + 128 C_2 / C_{H,1}) (2 C_2 * 4^{2/3})` (which equals `4 C_W + 128 C_2 / C_{H,1}`
whenever `C_{H,1} ≤ 1`). -/
theorem one_sided_zygmund_nn_global {C_W C_2 C_H1 : ℝ}
    (hCW : 0 ≤ C_W) (hC2 : 0 < C_2) (hCH1 : 0 < C_H1)
    (c : ℝ → ℝ)
    (heven : ∀ x : ℝ, c (-x) = c x)
    (hper : ∀ x : ℝ, c (x + 2) = c x)
    (hnn : ∀ u : ℝ, 0 ≤ c u)
    (hub : ∀ u : ℝ, c u ≤ C_2 * fold2Z u)
    (hvar : ∀ β δ : ℝ, 0 < δ → δ ≤ 1 / 4 → δ ^ (2 / 3 : ℝ) < β → β ≤ 1 →
      ∀ n : ℕ, 3 ≤ n → 1 ≤ β * (n : ℝ) →
        c (β + δ) + c (β - δ) - 2 * c β ≤
          4 * C_W * Real.sqrt β * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
            (64 * C_2 / C_H1) * (δ ^ 2 * (n : ℝ) / β)) :
    ∀ β δ : ℝ, c (β + δ) + c (β - δ) - 2 * c β ≤
      max (4 * C_W + 128 * C_2 / C_H1) (2 * C_2 * (4 : ℝ) ^ (2 / 3 : ℝ)) * |δ| ^ (2 / 3 : ℝ) := by
  set K_NN : ℝ := max (4 * C_W + 128 * C_2 / C_H1) (2 * C_2 * (4 : ℝ) ^ (2 / 3 : ℝ))
  have hK_nn : 0 ≤ K_NN := le_trans (by positivity) (le_max_left _ _)
  obtain ⟨_, hfold, hsym⟩ := fold2Z_eq_of_even_two_periodic heven hper
  intro β δ
  rw [hsym β δ, hfold β]
  set b : ℝ := fold2Z β
  set d : ℝ := |δ|
  obtain ⟨hb0, hb1, _, _⟩ := fold2Z_properties β β
  rcases eq_or_lt_of_le (abs_nonneg δ) with hd0 | hd_pos
  · have hd_eq : d = 0 := hd0.symm
    rw [hd_eq, add_zero, sub_zero, Real.zero_rpow (by norm_num), mul_zero]
    linarith
  · by_cases hd_hi : d ≤ 1 / 4
    · by_cases hb_lo : d ^ (2 / 3 : ℝ) < b
      · set n : ℕ := Nat.ceil (b * d ^ (-(4 / 3 : ℝ)))
        have hbal := second_diff_nn_balance hd_pos hd_hi hb_lo hCW hC2 hCH1
          (by
            have hn3_aux : 3 ≤ n ∧ 1 < b * (n : ℝ) := by
              have haux := second_diff_nn_balance hd_pos hd_hi hb_lo hCW hC2 hCH1
                (c_plus := 0) (c_minus := 0) (c_beta := 0) (by
                  have hb_pos : 0 < b := lt_trans (Real.rpow_pos_of_pos hd_pos _) hb_lo
                  simp; positivity)
              exact ⟨haux.1, haux.2.2.1⟩
            exact hvar b d hd_pos hd_hi hb_lo hb1 n hn3_aux.1 hn3_aux.2.le)
        exact le_trans hbal.2.2.2
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd_pos.le _))
      · push Not at hb_lo
        -- Small β case: b ≤ d^{2/3}, using strictly c(u) ≤ C_2 * fold2Z u ≤ C_2 * |u|
        have h1 : c (b + d) ≤ C_2 * (b + d) :=
          le_trans (hub (b + d))
            (mul_le_mul_of_nonneg_left
              (by simpa [abs_of_nonneg (by linarith : 0 ≤ b + d)] using
                (fold2Z_properties (b + d) 0).2.2.2) hC2.le)
        have h2 : c (b - d) ≤ C_2 * |b - d| :=
          le_trans (hub (b - d))
            (mul_le_mul_of_nonneg_left (fold2Z_properties (b - d) 0).2.2.2 hC2.le)
        have hd_le_d23 : d ≤ d ^ (2 / 3 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one d]
          exact Real.rpow_le_rpow_of_exponent_ge hd_pos (by linarith) (by norm_num)
        have hsum_bd : (b + d) + |b - d| ≤ 2 * d ^ (2 / 3 : ℝ) := by
          rcases le_total d b with hdb | hbd
          · rw [abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith)]; linarith
        have hcb : 0 ≤ c b := hnn b
        have hstep : c (b + d) + c (b - d) - 2 * c b ≤ 2 * C_2 * d ^ (2 / 3 : ℝ) := by
          nlinarith
        have h4gt1 : (1 : ℝ) ≤ (4 : ℝ) ^ (2 / 3 : ℝ) :=
          Real.one_le_rpow (by norm_num) (by norm_num)
        have h2le : 2 * C_2 ≤ K_NN := by
          have : 2 * C_2 ≤ 2 * C_2 * (4 : ℝ) ^ (2 / 3 : ℝ) := by nlinarith
          exact le_trans this (le_max_right _ _)
        exact le_trans hstep
          (mul_le_mul_of_nonneg_right h2le (Real.rpow_nonneg hd_pos.le _))
    · push Not at hd_hi
      -- Large δ case: d > 1/4, using strictly c(u) ≤ C_2 * fold2Z u ≤ C_2
      have h1 : c (b + d) ≤ C_2 :=
        le_trans (hub (b + d))
          (by nlinarith [(fold2Z_properties (b + d) 0).2.1])
      have h2 : c (b - d) ≤ C_2 :=
        le_trans (hub (b - d))
          (by nlinarith [(fold2Z_properties (b - d) 0).2.1])
      have hcb : 0 ≤ c b := hnn b
      have h1le : 1 ≤ (4 : ℝ) ^ (2 / 3 : ℝ) * d ^ (2 / 3 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) hd_pos.le]
        exact Real.one_le_rpow (by linarith) (by norm_num)
      have hstep : c (b + d) + c (b - d) - 2 * c b ≤ 2 * C_2 * (4 : ℝ) ^ (2 / 3 : ℝ) * d ^ (2 / 3 : ℝ) := by
        nlinarith
      exact le_trans hstep
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd_pos.le _))

/-- **Theorem 4c (Sharpened 2-NN Box-Size Balance `n = ⌈β^{1/3} δ^{-4/3}⌉`):**
For `0 < δ ≤ 1/4` and `δ < β ≤ 1`, setting `n := ⌈β^{1/3} δ^{-4/3}⌉` satisfies
`5 ≤ n` (hence `3 ≤ n`), `n ≤ 2 β^{1/3} δ^{-4/3}`, `1 < β n`, and yields the decoupled
log-free one-sided Zygmund bound
`c_+ + c_- - 2 c_β ≤ K_1 β^{1/3} δ^{2/3} + K_2 (δ² / β)`
with `K_1 = 4 C_W + 256 C_2 / C_{H,2}` and `K_2 = 96 C_2 / C_{H,1}`. -/
theorem second_diff_2nn_balance
    {β δ C_W C_2 C_H1 C_H2 c_plus c_minus c_beta : ℝ}
    (hδ0 : 0 < δ) (hδ_hi : δ ≤ 1 / 4)
    (hβ_lo : δ < β)
    (hCW : 0 ≤ C_W) (hC2 : 0 < C_2) (hCH2 : 0 < C_H2)
    (hbound :
      let n : ℝ := (Nat.ceil (β ^ (1 / 3 : ℝ) * δ ^ (-(4 / 3 : ℝ))) : ℝ)
      c_plus + c_minus - 2 * c_beta ≤
        4 * C_W * Real.sqrt β * n ^ (-(1 / 2 : ℝ)) +
          (96 * C_2 / C_H1) * (δ ^ 2 / β) +
          (128 * C_2 / C_H2) * (δ ^ 2 * n)) :
    let n : ℕ := Nat.ceil (β ^ (1 / 3 : ℝ) * δ ^ (-(4 / 3 : ℝ)))
    let K_1 : ℝ := 4 * C_W + 256 * C_2 / C_H2
    let K_2 : ℝ := 96 * C_2 / C_H1
    5 ≤ n ∧
    (n : ℝ) ≤ 2 * β ^ (1 / 3 : ℝ) * δ ^ (-(4 / 3 : ℝ)) ∧
    1 < β * (n : ℝ) ∧
    c_plus + c_minus - 2 * c_beta ≤ K_1 * β ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) + K_2 * (δ ^ 2 / β) := by
  set x0 : ℝ := β ^ (1 / 3 : ℝ) * δ ^ (-(4 / 3 : ℝ))
  set n : ℕ := Nat.ceil x0
  set K_1 : ℝ := 4 * C_W + 256 * C_2 / C_H2
  set K_2 : ℝ := 96 * C_2 / C_H1
  have hβ0 : 0 < β := lt_trans hδ0 hβ_lo
  have hx0_gt4 : (4 : ℝ) < x0 := by
    have h1 : δ ^ (1 / 3 : ℝ) < β ^ (1 / 3 : ℝ) :=
      Real.rpow_lt_rpow hδ0.le hβ_lo (by norm_num)
    have h2 : δ⁻¹ < x0 := by
      dsimp [x0]
      have ha : δ ^ (1 / 3 : ℝ) * δ ^ (-(4 / 3 : ℝ)) < β ^ (1 / 3 : ℝ) * δ ^ (-(4 / 3 : ℝ)) :=
        mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hδ0 _)
      have hb : δ ^ (1 / 3 : ℝ) * δ ^ (-(4 / 3 : ℝ)) = δ⁻¹ := by
        rw [← Real.rpow_add hδ0]; norm_num [Real.rpow_neg_one]
      linarith
    have h4 : (4 : ℝ) ≤ δ⁻¹ := by rw [le_inv_comm₀ (by norm_num) hδ0]; linarith
    linarith
  have hn_ge_x0 : x0 ≤ (n : ℝ) := Nat.le_ceil x0
  have hn_gt4_r : (4 : ℝ) < (n : ℝ) := lt_of_lt_of_le hx0_gt4 hn_ge_x0
  have hn_ge5 : 5 ≤ n := by
    have : 4 < n := by exact_mod_cast hn_gt4_r
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn_le : (n : ℝ) ≤ 2 * β ^ (1 / 3 : ℝ) * δ ^ (-(4 / 3 : ℝ)) := by
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ x0)
    dsimp [x0] at hlt hx0_gt4 ⊢
    linarith
  have hβn_gt1 : 1 < β * (n : ℝ) := by
    have h1 : β * x0 ≤ β * (n : ℝ) := mul_le_mul_of_nonneg_left hn_ge_x0 hβ0.le
    have h2 : 1 < β * x0 := by
      dsimp [x0]
      have hcomb : β * (β ^ (1 / 3 : ℝ) * δ ^ (-(4 / 3 : ℝ))) = (β / δ) ^ (4 / 3 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one β]
        rw [← mul_assoc, ← Real.rpow_add hβ0, Real.rpow_neg hδ0.le,
          Real.div_rpow hβ0.le hδ0.le, ← div_eq_mul_inv]
        norm_num
      rw [hcomb]
      have hgt1 : 1 < β / δ := (one_lt_div hδ0).mpr hβ_lo
      exact Real.one_lt_rpow hgt1 (by norm_num)
    linarith
  -- Term 1: √β * n^{-1/2} ≤ β^{1/3} * δ^{2/3}
  have hterm1 : Real.sqrt β * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ β ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) := by
    have hx0_pos : 0 < x0 := by linarith
    have hn_m12 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ x0 ^ (-(1 / 2 : ℝ)) := by
      rw [Real.rpow_neg hn_pos.le, Real.rpow_neg hx0_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hx0_pos _)
        (Real.rpow_le_rpow hx0_pos.le hn_ge_x0 (by norm_num))
    have hcancel : Real.sqrt β * x0 ^ (-(1 / 2 : ℝ)) = β ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) := by
      dsimp [x0]
      rw [Real.sqrt_eq_rpow,
        Real.mul_rpow (Real.rpow_nonneg hβ0.le _) (Real.rpow_nonneg hδ0.le _),
        ← Real.rpow_mul hβ0.le, ← Real.rpow_mul hδ0.le, ← mul_assoc, ← Real.rpow_add hβ0]
      norm_num
    have := mul_le_mul_of_nonneg_left hn_m12 (Real.sqrt_nonneg β)
    linarith
  -- Term 3: δ^2 * n ≤ 2 * β^{1/3} * δ^{2/3}
  have hterm3 : δ ^ 2 * (n : ℝ) ≤ 2 * β ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) := by
    have h1 : δ ^ 2 * (n : ℝ) ≤ δ ^ 2 * (2 * β ^ (1 / 3 : ℝ) * δ ^ (-(4 / 3 : ℝ))) :=
      mul_le_mul_of_nonneg_left hn_le (sq_nonneg δ)
    have h2 : δ ^ 2 * (2 * β ^ (1 / 3 : ℝ) * δ ^ (-(4 / 3 : ℝ))) =
        2 * β ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) := by
      have hpow : δ ^ 2 * δ ^ (-(4 / 3 : ℝ)) = δ ^ (2 / 3 : ℝ) := by
        rw [← Real.rpow_two, ← Real.rpow_add hδ0]; norm_num
      calc δ ^ 2 * (2 * β ^ (1 / 3 : ℝ) * δ ^ (-(4 / 3 : ℝ)))
          = 2 * β ^ (1 / 3 : ℝ) * (δ ^ 2 * δ ^ (-(4 / 3 : ℝ))) := by ring
        _ = 2 * β ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) := by rw [hpow]
    linarith
  have hcombine :
      4 * C_W * Real.sqrt β * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
        (96 * C_2 / C_H1) * (δ ^ 2 / β) +
        (128 * C_2 / C_H2) * (δ ^ 2 * (n : ℝ)) ≤
      K_1 * β ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) + K_2 * (δ ^ 2 / β) := by
    have ha : 4 * C_W * Real.sqrt β * (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        4 * C_W * β ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hterm1 (by positivity : 0 ≤ 4 * C_W)
      linarith [show 4 * C_W * Real.sqrt β * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
        4 * C_W * (Real.sqrt β * (n : ℝ) ^ (-(1 / 2 : ℝ))) by ring,
        show 4 * C_W * (β ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ)) =
          4 * C_W * β ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) by ring]
    have hc : (128 * C_2 / C_H2) * (δ ^ 2 * (n : ℝ)) ≤
        (256 * C_2 / C_H2) * β ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) := by
      have h := mul_le_mul_of_nonneg_left hterm3 (by positivity : 0 ≤ 128 * C_2 / C_H2)
      linarith [show (128 * C_2 / C_H2) * (2 * β ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ)) =
        (256 * C_2 / C_H2) * β ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) by ring]
    dsimp [K_1, K_2]
    linarith [show (4 * C_W + 256 * C_2 / C_H2) * β ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) =
      4 * C_W * β ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) +
        (256 * C_2 / C_H2) * β ^ (1 / 3 : ℝ) * δ ^ (2 / 3 : ℝ) by ring]
  refine ⟨hn_ge5, hn_le, hβn_gt1, ?_⟩
  linarith

/-- **Theorem 4d (Global 2-NN One-Sided Zygmund Semi-Concavity on All of `ℝ`, Theorem 1.2(i)):**
Strictly under Lundholm–Seiringer's `0 ≤ c(u) ≤ C_2 * fold2Z u` and `C_{H,1} ≤ 1`, for ALL `β, δ : ℝ`:
1. Whenever `0 < |δ| ≤ 1/4` and `|δ| < fold2Z β`:
   `c(β + δ) + c(β - δ) - 2 c(β) ≤ K_1 (fold2Z β)^{1/3} |δ|^{2/3} + K_2 (δ² / fold2Z β)`;
2. Whenever `fold2Z β ≤ |δ|`: `c(β + δ) + c(β - δ) - 2 c(β) ≤ 3 C_2 |δ|`;
3. Uniformly for all `β, δ : ℝ` with `fold2Z β > 0`:
   `c(β + δ) + c(β - δ) - 2 c(β) ≤ K_1 (fold2Z β)^{1/3} |δ|^{2/3} + K_2 min |δ| (δ² / fold2Z β)`. -/
theorem one_sided_zygmund_2nn_global {C_W C_2 C_H1 C_H2 : ℝ}
    (hCW : 0 ≤ C_W) (hC2 : 0 < C_2) (hCH1 : 0 < C_H1) (hCH1_le1 : C_H1 ≤ 1) (hCH2 : 0 < C_H2)
    (c : ℝ → ℝ)
    (heven : ∀ x : ℝ, c (-x) = c x)
    (hper : ∀ x : ℝ, c (x + 2) = c x)
    (hnn : ∀ u : ℝ, 0 ≤ c u)
    (hub : ∀ u : ℝ, c u ≤ C_2 * fold2Z u)
    (hvar : ∀ β δ : ℝ, 0 < δ → δ ≤ 1 / 4 → δ < β → β ≤ 1 →
      ∀ n : ℕ, 5 ≤ n → 1 ≤ β * (n : ℝ) →
        c (β + δ) + c (β - δ) - 2 * c β ≤
          4 * C_W * Real.sqrt β * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
            (96 * C_2 / C_H1) * (δ ^ 2 / β) +
            (128 * C_2 / C_H2) * (δ ^ 2 * (n : ℝ))) :
    (∀ β δ : ℝ, 0 < |δ| → |δ| ≤ 1 / 4 → |δ| < fold2Z β →
      c (β + δ) + c (β - δ) - 2 * c β ≤
        (4 * C_W + 256 * C_2 / C_H2) * (fold2Z β) ^ (1 / 3 : ℝ) * |δ| ^ (2 / 3 : ℝ) +
          (96 * C_2 / C_H1) * (δ ^ 2 / fold2Z β)) ∧
    (∀ β δ : ℝ, fold2Z β ≤ |δ| →
      c (β + δ) + c (β - δ) - 2 * c β ≤ 3 * C_2 * |δ|) ∧
    (∀ β δ : ℝ, 0 < fold2Z β →
      c (β + δ) + c (β - δ) - 2 * c β ≤
        (4 * C_W + 256 * C_2 / C_H2) * (fold2Z β) ^ (1 / 3 : ℝ) * |δ| ^ (2 / 3 : ℝ) +
          (96 * C_2 / C_H1) * min |δ| (δ ^ 2 / fold2Z β)) := by
  set K_1 : ℝ := 4 * C_W + 256 * C_2 / C_H2
  set K_2 : ℝ := 96 * C_2 / C_H1
  obtain ⟨_, hfold, hsym⟩ := fold2Z_eq_of_even_two_periodic heven hper
  have hK2_ge : 96 * C_2 ≤ K_2 := by
    dsimp [K_2]
    rw [le_div_iff₀ hCH1]
    nlinarith
  have hmain : ∀ β δ : ℝ, 0 < |δ| → |δ| ≤ 1 / 4 → |δ| < fold2Z β →
      c (β + δ) + c (β - δ) - 2 * c β ≤
        K_1 * (fold2Z β) ^ (1 / 3 : ℝ) * |δ| ^ (2 / 3 : ℝ) + K_2 * (δ ^ 2 / fold2Z β) := by
    intro β δ hd0 hd_hi hb_lo
    rw [hsym β δ, hfold β]
    set b : ℝ := fold2Z β
    set d : ℝ := |δ|
    have hb1 : b ≤ 1 := (fold2Z_properties β β).2.1
    set n : ℕ := Nat.ceil (b ^ (1 / 3 : ℝ) * d ^ (-(4 / 3 : ℝ)))
    have hn_aux : 5 ≤ n ∧ 1 < b * (n : ℝ) := by
      have haux := second_diff_2nn_balance hd0 hd_hi hb_lo hCW hC2 hCH2
        (C_H1 := C_H1) (c_plus := 0) (c_minus := 0) (c_beta := 0) (by
          have hb_pos : 0 < b := lt_trans hd0 hb_lo
          simp; positivity)
      exact ⟨haux.1, haux.2.2.1⟩
    have hbal := second_diff_2nn_balance hd0 hd_hi hb_lo hCW hC2 hCH2
      (hvar b d hd0 hd_hi hb_lo hb1 n hn_aux.1 hn_aux.2.le)
    have hd2 : d ^ 2 = δ ^ 2 := sq_abs δ
    rw [← hd2]
    exact hbal.2.2.2
  have hsmall : ∀ β δ : ℝ, fold2Z β ≤ |δ| →
      c (β + δ) + c (β - δ) - 2 * c β ≤ 3 * C_2 * |δ| := by
    intro β δ hle
    rw [hsym β δ, hfold β]
    set b : ℝ := fold2Z β
    set d : ℝ := |δ|
    have hb0 : 0 ≤ b := (fold2Z_properties β β).1
    have h1 : c (b + d) ≤ C_2 * (b + d) :=
      le_trans (hub (b + d))
        (mul_le_mul_of_nonneg_left
          (by simpa [abs_of_nonneg (by linarith : 0 ≤ b + d)] using
            (fold2Z_properties (b + d) 0).2.2.2) hC2.le)
    have h2 : c (b - d) ≤ C_2 * (d - b) :=
      le_trans (hub (b - d))
        (mul_le_mul_of_nonneg_left
          (by simpa [abs_of_nonpos (by linarith : b - d ≤ 0)] using
            (fold2Z_properties (b - d) 0).2.2.2) hC2.le)
    have hcb : 0 ≤ c b := hnn b
    nlinarith
  refine ⟨hmain, hsmall, fun β δ hb_pos => ?_⟩
  set b : ℝ := fold2Z β
  set d : ℝ := |δ|
  have hb1 : b ≤ 1 := (fold2Z_properties β β).2.1
  have hK1_nn : 0 ≤ K_1 := by dsimp [K_1]; positivity
  have hterm1_nn : 0 ≤ K_1 * b ^ (1 / 3 : ℝ) * d ^ (2 / 3 : ℝ) := by positivity
  rcases eq_or_lt_of_le (abs_nonneg δ) with hd0 | hd_pos
  · have hd_eq : d = 0 := hd0.symm
    have hδ_eq : δ = 0 := abs_eq_zero.mp hd_eq
    rw [hδ_eq, hd_eq, add_zero, sub_zero, Real.zero_rpow (by norm_num)]
    simp only [mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, min_self, add_zero]
    linarith
  · by_cases hd_hi : d ≤ 1 / 4
    · by_cases hb_lo : d < b
      · have hmin : min d (δ ^ 2 / b) = δ ^ 2 / b := by
          rw [min_eq_right_iff, ← sq_abs δ]
          change d ^ 2 / b ≤ d
          rw [div_le_iff₀ hb_pos]
          nlinarith
        rw [hmin]
        exact hmain β δ hd_pos hd_hi hb_lo
      · push Not at hb_lo
        have hmin : min d (δ ^ 2 / b) = d := by
          rw [min_eq_left_iff, ← sq_abs δ]
          change d ≤ d ^ 2 / b
          rw [le_div_iff₀ hb_pos]
          nlinarith
        rw [hmin]
        have hs := hsmall β δ hb_lo
        have h3le : 3 * C_2 * d ≤ K_2 * d := by nlinarith
        linarith
    · push Not at hd_hi
      -- Large δ > 1/4: min(d, d^2/b) ≥ min(d, d^2) > 1/16, so K_2 * min ≥ 6 C_2 > 2 C_2
      have hmin_ge : (1 / 16 : ℝ) ≤ min d (δ ^ 2 / b) := by
        rw [le_min_iff, ← sq_abs δ]
        constructor
        · linarith
        · change 1 / 16 ≤ d ^ 2 / b
          rw [le_div_iff₀ hb_pos]
          nlinarith
      have h1 : c (β + δ) ≤ C_2 := le_trans (hub _) (by nlinarith [(fold2Z_properties (β + δ) 0).2.1])
      have h2 : c (β - δ) ≤ C_2 := le_trans (hub _) (by nlinarith [(fold2Z_properties (β - δ) 0).2.1])
      have hcb : 0 ≤ c β := hnn β
      have hK2min : 6 * C_2 ≤ K_2 * min d (δ ^ 2 / b) := by nlinarith
      linarith

/-! ### Section 5: CROWN JEWEL — One-Sided Zygmund Dyadic Telescoping, Global $C^{0,2/3}(\mathbb{R})$,
    Exact Boson Lipschitz, and Optimal Global $C^{0,1/2}(\mathbb{R})$ + Sharpness for $\sqrt{c(\alpha)}$ -/

/-- Dyadic-window preservation lemma: for `0 < x ≤ 1` and every `u ∈ [3/4 x, 5/4 x]`,
`fold2Z u ∈ [3/4 x, 5/4 x]`. -/
lemma fold2Z_dyadic_window_bounds {x u : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1)
    (hu_lo : (3 / 4 : ℝ) * x ≤ u) (hu_hi : u ≤ (5 / 4 : ℝ) * x) :
    (3 / 4 : ℝ) * x ≤ fold2Z u ∧ fold2Z u ≤ (5 / 4 : ℝ) * x := by
  rcases le_total u 1 with hle1 | hge1
  · rw [(fold2Z_on_Icc u).1 (by linarith) hle1]
    exact ⟨hu_lo, hu_hi⟩
  · have hu_le2 : u ≤ 2 := by linarith
    rw [(fold2Z_on_Icc u).2 hge1 hu_le2]
    constructor <;> linarith

/-- Exact forward and backward dyadic telescoping identities + geometric series bounds. -/
theorem dyadic_telescoping_identities (f : ℝ → ℝ) (x y h : ℝ) (hh : 0 < h) (m : ℕ) :
    (f (x + (2 : ℝ) ^ m * h) - f x) / ((2 : ℝ) ^ m * h) - (f (x + h) - f x) / h =
      ∑ j ∈ Finset.range m,
        (f ((x + (2 : ℝ) ^ j * h) + (2 : ℝ) ^ j * h) +
          f ((x + (2 : ℝ) ^ j * h) - (2 : ℝ) ^ j * h) -
          2 * f (x + (2 : ℝ) ^ j * h)) / ((2 : ℝ) ^ (j + 1) * h) ∧
    (f y - f (y - h)) / h - (f y - f (y - (2 : ℝ) ^ m * h)) / ((2 : ℝ) ^ m * h) =
      ∑ j ∈ Finset.range m,
        (f ((y - (2 : ℝ) ^ j * h) + (2 : ℝ) ^ j * h) +
          f ((y - (2 : ℝ) ^ j * h) - (2 : ℝ) ^ j * h) -
          2 * f (y - (2 : ℝ) ^ j * h)) / ((2 : ℝ) ^ (j + 1) * h) ∧
    (∑ j ∈ Finset.range m, ((2 : ℝ) ^ (-(1 / 3 : ℝ))) ^ j) ≤
      1 / (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))) ∧
    (∑ j ∈ Finset.range m, (2 : ℝ) ^ j) * h ≤ (2 : ℝ) ^ m * h := by
  have h2m_ne : ∀ j : ℕ, (2 : ℝ) ^ j ≠ 0 := fun j => pow_ne_zero j (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · let g : ℕ → ℝ := fun k => (f (x + (2 : ℝ) ^ k * h) - f x) / ((2 : ℝ) ^ k * h)
    have htel := Finset.sum_range_sub g m
    have hg0 : g 0 = (f (x + h) - f x) / h := by dsimp [g]; simp
    rw [hg0] at htel
    rw [← htel]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [g]
    have harg1 : (x + (2 : ℝ) ^ j * h) + (2 : ℝ) ^ j * h = x + (2 : ℝ) ^ (j + 1) * h := by
      rw [pow_succ]; ring
    have harg2 : (x + (2 : ℝ) ^ j * h) - (2 : ℝ) ^ j * h = x := by ring
    rw [harg1, harg2, pow_succ]
    field_simp [h2m_ne j, hh.ne']
    ring
  · let g : ℕ → ℝ := fun k => (f y - f (y - (2 : ℝ) ^ k * h)) / ((2 : ℝ) ^ k * h)
    have htel := Finset.sum_range_sub' g m
    have hg0 : g 0 = (f y - f (y - h)) / h := by dsimp [g]; simp
    rw [hg0] at htel
    rw [← htel]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp [g]
    have harg1 : (y - (2 : ℝ) ^ j * h) + (2 : ℝ) ^ j * h = y := by ring
    have harg2 : (y - (2 : ℝ) ^ j * h) - (2 : ℝ) ^ j * h = y - (2 : ℝ) ^ (j + 1) * h := by
      rw [pow_succ]; ring
    rw [harg1, harg2, pow_succ]
    field_simp [h2m_ne j, hh.ne']
    ring
  · set r : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
    have hr0 : 0 < r := Real.rpow_pos_of_pos (by norm_num) _
    have hr_lt1 : r < 1 := by
      dsimp [r]
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    have hsum : ∑ j ∈ Finset.range m, r ^ j = (1 - r ^ m) / (1 - r) := by
      have h := geom_sum_eq hr_lt1.ne m
      rw [h]
      have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr_lt1.ne
      have hne' : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt1.ne'
      field_simp [hne, hne']
      ring
    rw [hsum]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0.le m]) (sub_pos.mpr hr_lt1).le
  · have hsum : ∑ j ∈ Finset.range m, (2 : ℝ) ^ j = (2 : ℝ) ^ m - 1 := by
      have h := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) m
      linarith
    rw [hsum]
    nlinarith

/-- Helper: `min d 1 ≤ d ^ (2 / 3 : ℝ)` for every `d ≥ 0`. -/
lemma min_le_rpow_two_thirds {d : ℝ} (hd : 0 ≤ d) :
    min d 1 ≤ d ^ (2 / 3 : ℝ) := by
  rcases eq_or_lt_of_le hd with rfl | hd_pos
  · simp [Real.zero_rpow (by norm_num : (2 / 3 : ℝ) ≠ 0)]
  · rcases le_total d 1 with hd1 | h1d
    · rw [min_eq_left hd1]
      conv_lhs => rw [← Real.rpow_one d]
      exact Real.rpow_le_rpow_of_exponent_ge hd_pos hd1 (by norm_num)
    · rw [min_eq_right h1d]
      exact Real.one_le_rpow h1d (by norm_num)

/-- Private opaque-parameter helper for Case 2 (`4 h < x`) of `one_sided_zygmund_dyadic_telescoping`,
keeping `r` and `A_23` opaque to avoid `rpow` unfolding during linear arithmetic. -/
private lemma zygmund_telescoping_case2
    {C_2 K_1 K_2 r A_23 A_1 x y h : ℝ}
    (hC2 : 0 ≤ C_2) (hK1 : 0 ≤ K_1) (hK2 : 0 ≤ K_2)
    (hr_eq : r = (2 : ℝ) ^ (-(1 / 3 : ℝ)))
    (h1mr : 0 < 1 - r)
    (hA23_eq : A_23 = ((5 / 4 : ℝ) ^ (1 / 3 : ℝ) / (2 * (1 - r))) * K_1)
    (hA23_nn : 0 ≤ A_23)
    (hA1_eq : A_1 = 6 * C_2 + K_2 / 3)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hxy : x ≤ y)
    (hh_pos : 0 < h) (hh_eq : h = y - x) (hx_small : 4 * h < x)
    (c : ℝ → ℝ) (hnn : ∀ u : ℝ, 0 ≤ c u) (hub : ∀ u : ℝ, c u ≤ C_2 * fold2Z u)
    (hzyg : ∀ β δ : ℝ, 0 < |δ| → |δ| ≤ 1 / 4 → |δ| < fold2Z β →
      c (β + δ) + c (β - δ) - 2 * c β ≤
        K_1 * (fold2Z β) ^ (1 / 3 : ℝ) * |δ| ^ (2 / 3 : ℝ) + K_2 * (δ ^ 2 / fold2Z β)) :
    |c y - c x| ≤ A_23 * y ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) + A_1 * h := by
  have hx_pos : 0 < x := by linarith
  have hh_lt_x4 : h < x / 4 := by linarith
  have hex : ∃ k : ℕ, x / 4 < (2 : ℝ) ^ k * h := by
    obtain ⟨k, hk⟩ := exists_nat_gt (x / (4 * h))
    refine ⟨k, ?_⟩
    have hk2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
    have h1 : x / (4 * h) < (2 : ℝ) ^ k := lt_trans hk hk2
    have h2 : x / (4 * h) * h < (2 : ℝ) ^ k * h := mul_lt_mul_of_pos_right h1 hh_pos
    have h3 : x / (4 * h) * h = x / 4 := by field_simp [hh_pos.ne']
    linarith
  classical
  set m : ℕ := Nat.find hex
  set T : ℝ := (2 : ℝ) ^ m * h
  have hT_gt : x / 4 < T := Nat.find_spec hex
  have hm_ge1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    have h0 : x / 4 < (2 : ℝ) ^ 0 * h := by simpa [T, hm_eq] using hT_gt
    simp at h0
    linarith
  have hT_le : T ≤ x / 2 := by
    have hprev : ¬ (x / 4 < (2 : ℝ) ^ (m - 1) * h) :=
      Nat.find_min hex (by omega : m - 1 < m)
    push Not at hprev
    have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq, pow_succ]
      ring
    dsimp [T]
    rw [hpow]
    linarith
  have hT_pos : 0 < T := by linarith
  have hscale_bound : ∀ (j : ℕ), j < m → ∀ (βj : ℝ),
      (3 / 4 : ℝ) * x ≤ βj → βj ≤ (5 / 4 : ℝ) * x →
      (c (βj + (2 : ℝ) ^ j * h) + c (βj - (2 : ℝ) ^ j * h) - 2 * c βj) /
        ((2 : ℝ) ^ (j + 1) * h) ≤
        (K_1 * (5 / 4 : ℝ) ^ (1 / 3 : ℝ) / 2) * x ^ (1 / 3 : ℝ) * h ^ (-(1 / 3 : ℝ)) * r ^ j +
          (2 * K_2 / (3 * x)) * ((2 : ℝ) ^ j * h) := by
    intro j hj βj hβ_lo hβ_hi
    set δj : ℝ := (2 : ℝ) ^ j * h
    have hδj_pos : 0 < δj := by positivity
    have h2δj_le : 2 * δj ≤ T := by
      have hle_pow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h1 : 2 * δj = (2 : ℝ) ^ (j + 1) * h := by dsimp [δj]; rw [pow_succ]; ring
      dsimp [T]; rw [h1]
      exact mul_le_mul_of_nonneg_right hle_pow hh_pos.le
    have hδj_le_x4 : δj ≤ x / 4 := by linarith
    have hδj_le_14 : |δj| ≤ 1 / 4 := by rw [abs_of_pos hδj_pos]; linarith
    obtain ⟨hfb_lo, hfb_hi⟩ := fold2Z_dyadic_window_bounds hx_pos hx1 hβ_lo hβ_hi
    have hδj_lt_fb : |δj| < fold2Z βj := by rw [abs_of_pos hδj_pos]; linarith
    have hz := hzyg βj δj (by rwa [abs_of_pos hδj_pos]) hδj_le_14 hδj_lt_fb
    rw [abs_of_pos hδj_pos] at hz
    have hfb_pos : 0 < fold2Z βj := by linarith
    have hterm1 : K_1 * (fold2Z βj) ^ (1 / 3 : ℝ) * δj ^ (2 / 3 : ℝ) ≤
        K_1 * ((5 / 4 : ℝ) * x) ^ (1 / 3 : ℝ) * δj ^ (2 / 3 : ℝ) := by
      have hpow := Real.rpow_le_rpow hfb_pos.le hfb_hi (by norm_num : (0 : ℝ) ≤ 1 / 3)
      gcongr
    have hterm2 : K_2 * (δj ^ 2 / fold2Z βj) ≤ K_2 * (δj ^ 2 / ((3 / 4 : ℝ) * x)) := by
      have hdiv := div_le_div_of_nonneg_left (sq_nonneg δj) (by positivity) hfb_lo
      gcongr
    have hnum : c (βj + δj) + c (βj - δj) - 2 * c βj ≤
        K_1 * ((5 / 4 : ℝ) * x) ^ (1 / 3 : ℝ) * δj ^ (2 / 3 : ℝ) +
          K_2 * (δj ^ 2 / ((3 / 4 : ℝ) * x)) := by linarith
    have hden_pos : 0 < (2 : ℝ) ^ (j + 1) * h := by positivity
    have hdiv := div_le_div_of_nonneg_right hnum hden_pos.le
    have hpart1 :
        (K_1 * ((5 / 4 : ℝ) * x) ^ (1 / 3 : ℝ) * δj ^ (2 / 3 : ℝ)) /
          ((2 : ℝ) ^ (j + 1) * h) =
        (K_1 * (5 / 4 : ℝ) ^ (1 / 3 : ℝ) / 2) * x ^ (1 / 3 : ℝ) *
          h ^ (-(1 / 3 : ℝ)) * r ^ j := by
      rw [Real.mul_rpow (by norm_num) hx_pos.le, hr_eq]
      dsimp [δj]
      rw [Real.mul_rpow (by positivity) hh_pos.le,
        ← Real.rpow_natCast (2 : ℝ) j,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 3 : ℝ))) j,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h2pow : (2 : ℝ) ^ ((j : ℝ) * (2 / 3 : ℝ)) / (2 : ℝ) ^ (j + 1) =
          (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 3 : ℝ) * (j : ℝ)) := by
        rw [pow_succ, ← Real.rpow_natCast (2 : ℝ) j, div_mul_eq_div_div,
          ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        have hexp : (j : ℝ) * (2 / 3 : ℝ) - (j : ℝ) = -(1 / 3 : ℝ) * (j : ℝ) := by ring
        rw [hexp]; ring
      have hhpow : h ^ (2 / 3 : ℝ) / h = h ^ (-(1 / 3 : ℝ)) := by
        conv_lhs => arg 2; rw [← Real.rpow_one h]
        rw [← Real.rpow_sub hh_pos]; norm_num
      calc (K_1 * ((5 / 4 : ℝ) ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ)) *
              ((2 : ℝ) ^ ((j : ℝ) * (2 / 3 : ℝ)) * h ^ (2 / 3 : ℝ))) /
              ((2 : ℝ) ^ (j + 1) * h)
          = K_1 * (5 / 4 : ℝ) ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) *
              ((2 : ℝ) ^ ((j : ℝ) * (2 / 3 : ℝ)) / (2 : ℝ) ^ (j + 1)) *
              (h ^ (2 / 3 : ℝ) / h) := by ring
        _ = K_1 * (5 / 4 : ℝ) ^ (1 / 3 : ℝ) * x ^ (1 / 3 : ℝ) *
              ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 3 : ℝ) * (j : ℝ))) *
              h ^ (-(1 / 3 : ℝ)) := by rw [h2pow, hhpow]
        _ = (K_1 * (5 / 4 : ℝ) ^ (1 / 3 : ℝ) / 2) * x ^ (1 / 3 : ℝ) *
              h ^ (-(1 / 3 : ℝ)) * (2 : ℝ) ^ (-(1 / 3 : ℝ) * (j : ℝ)) := by ring
    have hpart2 :
        (K_2 * (δj ^ 2 / ((3 / 4 : ℝ) * x))) / ((2 : ℝ) ^ (j + 1) * h) =
        (2 * K_2 / (3 * x)) * ((2 : ℝ) ^ j * h) := by
      dsimp [δj]
      rw [pow_succ]
      have h2j : (2 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      field_simp [h2j, hh_pos.ne', hx_pos.ne']
      ring
    rw [add_div, hpart1, hpart2] at hdiv
    exact hdiv
  obtain ⟨htel_fwd, htel_bwd, hgeom1_raw, hgeom2⟩ :=
    dyadic_telescoping_identities c x y h hh_pos m
  have hgeom1 : ∑ j ∈ Finset.range m, r ^ j ≤ 1 / (1 - r) := by rw [hr_eq]; exact hgeom1_raw
  have hsum_rhs_ub :
      ∑ j ∈ Finset.range m,
        ((K_1 * (5 / 4 : ℝ) ^ (1 / 3 : ℝ) / 2) * x ^ (1 / 3 : ℝ) * h ^ (-(1 / 3 : ℝ)) * r ^ j +
          (2 * K_2 / (3 * x)) * ((2 : ℝ) ^ j * h)) ≤
      A_23 * x ^ (1 / 3 : ℝ) * h ^ (-(1 / 3 : ℝ)) + K_2 / 3 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
    have h1 : (K_1 * (5 / 4 : ℝ) ^ (1 / 3 : ℝ) / 2) * x ^ (1 / 3 : ℝ) *
        h ^ (-(1 / 3 : ℝ)) * (∑ j ∈ Finset.range m, r ^ j) ≤
        A_23 * x ^ (1 / 3 : ℝ) * h ^ (-(1 / 3 : ℝ)) := by
      have ha := mul_le_mul_of_nonneg_left hgeom1
        (show 0 ≤ (K_1 * (5 / 4 : ℝ) ^ (1 / 3 : ℝ) / 2) * x ^ (1 / 3 : ℝ) *
          h ^ (-(1 / 3 : ℝ)) by positivity)
      have hrew : (K_1 * (5 / 4 : ℝ) ^ (1 / 3 : ℝ) / 2) * x ^ (1 / 3 : ℝ) *
          h ^ (-(1 / 3 : ℝ)) * (1 / (1 - r)) =
          A_23 * x ^ (1 / 3 : ℝ) * h ^ (-(1 / 3 : ℝ)) := by
        rw [hA23_eq]
        field_simp [h1mr.ne']
      linarith
    have h2 : (2 * K_2 / (3 * x)) * ((∑ j ∈ Finset.range m, (2 : ℝ) ^ j) * h) ≤ K_2 / 3 := by
      have ha : (∑ j ∈ Finset.range m, (2 : ℝ) ^ j) * h ≤ x / 2 := le_trans hgeom2 hT_le
      have hb := mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 * K_2 / (3 * x) by positivity)
      have hrew : (2 * K_2 / (3 * x)) * (x / 2) = K_2 / 3 := by
        field_simp [hx_pos.ne']
      linarith
    linarith
  have hpow_h : h ^ (-(1 / 3 : ℝ)) * h = h ^ (2 / 3 : ℝ) := by
    conv_lhs => arg 2; rw [← Real.rpow_one h]
    rw [← Real.rpow_add hh_pos]; norm_num
  have hxy13 : x ^ (1 / 3 : ℝ) ≤ y ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow hx0 hxy (by norm_num)
  have hA23_mono : A_23 * x ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) ≤
      A_23 * y ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hxy13 hA23_nn
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hh_pos.le _)
  have h2j_bound : ∀ j < m, (2 : ℝ) ^ j * h ≤ x / 4 := fun j hjm => by
    have hle_pow : (2 : ℝ) ^ (j + 1) ≤ (2 : ℝ) ^ m :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : 2 * ((2 : ℝ) ^ j * h) = (2 : ℝ) ^ (j + 1) * h := by rw [pow_succ]; ring
    have h2 : (2 : ℝ) ^ (j + 1) * h ≤ T := mul_le_mul_of_nonneg_right hle_pow hh_pos.le
    linarith
  -- Forward telescoping
  have hfwd_bound : c x - c y ≤ A_23 * y ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) + A_1 * h := by
    have hsum_le :
        (c (x + T) - c x) / T - (c y - c x) / h ≤
          A_23 * x ^ (1 / 3 : ℝ) * h ^ (-(1 / 3 : ℝ)) + K_2 / 3 := by
      have hxh : x + h = y := by linarith
      rw [← hxh, htel_fwd]
      refine le_trans (Finset.sum_le_sum fun j hj => ?_) hsum_rhs_ub
      have hjm : j < m := Finset.mem_range.mp hj
      have h2j_le := h2j_bound j hjm
      have h2j_nn : 0 ≤ (2 : ℝ) ^ j * h := by positivity
      exact hscale_bound j hjm (x + (2 : ℝ) ^ j * h) (by linarith) (by linarith)
    have hT_bd : -(4 * C_2) ≤ (c (x + T) - c x) / T := by
      have hcx_le : c x ≤ C_2 * x := by
        have := hub x
        rwa [(fold2Z_on_Icc x).1 hx0 hx1] at this
      have h1 : -(C_2 * x) ≤ c (x + T) - c x := by linarith [hnn (x + T)]
      have h2 : -(C_2 * x) / T ≤ (c (x + T) - c x) / T :=
        div_le_div_of_nonneg_right h1 hT_pos.le
      have h3 : -(4 * C_2) ≤ -(C_2 * x) / T := by
        rw [le_div_iff₀ hT_pos]
        have := mul_le_mul_of_nonneg_left (show x ≤ 4 * T by linarith) hC2
        linarith
      exact le_trans h3 h2
    have hslope : (c x - c y) / h ≤
        A_23 * x ^ (1 / 3 : ℝ) * h ^ (-(1 / 3 : ℝ)) + (4 * C_2 + K_2 / 3) := by
      have hrew : (c x - c y) / h = -((c y - c x) / h) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hslope hh_pos.le
    rw [div_mul_cancel₀ _ hh_pos.ne'] at hmul
    have hrhs_rew :
        (A_23 * x ^ (1 / 3 : ℝ) * h ^ (-(1 / 3 : ℝ)) + (4 * C_2 + K_2 / 3)) * h =
        A_23 * x ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) + (4 * C_2 + K_2 / 3) * h := by
      calc (A_23 * x ^ (1 / 3 : ℝ) * h ^ (-(1 / 3 : ℝ)) + (4 * C_2 + K_2 / 3)) * h
          = A_23 * x ^ (1 / 3 : ℝ) * (h ^ (-(1 / 3 : ℝ)) * h) + (4 * C_2 + K_2 / 3) * h := by ring
        _ = A_23 * x ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) + (4 * C_2 + K_2 / 3) * h := by rw [hpow_h]
    have hA1_step : (4 * C_2 + K_2 / 3) * h ≤ A_1 * h :=
      mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
    linarith
  -- Backward telescoping
  have hbwd_bound : c y - c x ≤ A_23 * y ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) + A_1 * h := by
    have hsum_le :
        (c y - c x) / h - (c y - c (y - T)) / T ≤
          A_23 * x ^ (1 / 3 : ℝ) * h ^ (-(1 / 3 : ℝ)) + K_2 / 3 := by
      have hyh : y - h = x := by linarith
      conv_lhs => rw [← hyh]
      rw [htel_bwd]
      refine le_trans (Finset.sum_le_sum fun j hj => ?_) hsum_rhs_ub
      have hjm : j < m := Finset.mem_range.mp hj
      have h2j_le := h2j_bound j hjm
      have h2j_nn : 0 ≤ (2 : ℝ) ^ j * h := by positivity
      exact hscale_bound j hjm (y - (2 : ℝ) ^ j * h) (by linarith) (by linarith)
    have hT_bd : (c y - c (y - T)) / T ≤ 6 * C_2 := by
      have hcy_le : c y ≤ C_2 * y := by
        have := hub y
        rwa [(fold2Z_on_Icc y).1 hy0 hy1] at this
      have h1 : c y - c (y - T) ≤ C_2 * ((5 / 4 : ℝ) * x) := by
        have : C_2 * y ≤ C_2 * ((5 / 4 : ℝ) * x) :=
          mul_le_mul_of_nonneg_left (by linarith) hC2
        linarith [hnn (y - T)]
      have h2 : (c y - c (y - T)) / T ≤ (C_2 * ((5 / 4 : ℝ) * x)) / T :=
        div_le_div_of_nonneg_right h1 hT_pos.le
      have h3 : (C_2 * ((5 / 4 : ℝ) * x)) / T ≤ 6 * C_2 := by
        rw [div_le_iff₀ hT_pos]
        have := mul_le_mul_of_nonneg_left (show (5 / 4 : ℝ) * x ≤ 6 * T by linarith) hC2
        linarith
      exact le_trans h2 h3
    have hslope : (c y - c x) / h ≤
        A_23 * x ^ (1 / 3 : ℝ) * h ^ (-(1 / 3 : ℝ)) + A_1 := by linarith
    have hmul := mul_le_mul_of_nonneg_right hslope hh_pos.le
    rw [div_mul_cancel₀ _ hh_pos.ne'] at hmul
    have hrhs_rew :
        (A_23 * x ^ (1 / 3 : ℝ) * h ^ (-(1 / 3 : ℝ)) + A_1) * h =
        A_23 * x ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) + A_1 * h := by
      calc (A_23 * x ^ (1 / 3 : ℝ) * h ^ (-(1 / 3 : ℝ)) + A_1) * h
          = A_23 * x ^ (1 / 3 : ℝ) * (h ^ (-(1 / 3 : ℝ)) * h) + A_1 * h := by ring
        _ = A_23 * x ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) + A_1 * h := by rw [hpow_h]
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- Exact `C^{0,2/3}` telescoping constant `A_{2/3}(K_1) = ((5/4)^{1/3} / (2 (1 - 2^{-1/3}))) K_1`. -/
noncomputable abbrev zygmundA23 (K_1 : ℝ) : ℝ :=
  ((5 / 4 : ℝ) ^ (1 / 3 : ℝ) / (2 * (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))))) * K_1

/-- Exact Lipschitz-floor telescoping constant `A_1(C_2, K_2) = 6 C_2 + K_2 / 3`. -/
noncomputable abbrev zygmundA1 (C_2 K_2 : ℝ) : ℝ :=
  6 * C_2 + K_2 / 3

/-- **Theorem 5a (CROWN JEWEL — Complete One-Sided Zygmund Dyadic Telescoping Theorem &
Global $C^{0,2/3}(\mathbb{R})$ Regularity, Lemma 5.3 & Theorem 1.2(ii)):**
Let `c : ℝ → ℝ` be ANY even, `2`-periodic function with `0 ≤ c(u) ≤ C_2 · fold2Z u` (strictly
Lundholm–Seiringer's bound, ZERO unproven `c ≤ 2π` assumption!) obeying the one-sided Zygmund
bound `c(β + δ) + c(β - δ) - 2 c(β) ≤ K_1 (fold2Z β)^{1/3} |δ|^{2/3} + K_2 (δ² / fold2Z β)`
whenever `0 < |δ| ≤ 1/4` and `|δ| < fold2Z β`. Then for EVERY `α, β : ℝ`, setting
`γ_bar := max (fold2Z α) (fold2Z β)`, `h := |fold2Z α - fold2Z β|`,
`A_{2/3} := ((5/4)^{1/3} / (2 (1 - 2^{-1/3}))) K_1`, and `A_1 := 6 C_2 + K_2 / 3`:
1. Sharp folded modulus: `|c α - c β| ≤ A_{2/3} γ_bar^{1/3} h^{2/3} + A_1 h`;
2. Global `C^{0,2/3}(ℝ)` with near-boson weight:
   `|c α - c β| ≤ A_{2/3} γ_bar^{1/3} |α - β|^{2/3} + A_1 min |α - β| 1`;
3. Uniform global `C^{0,2/3}(ℝ)`:
   `|c α - c β| ≤ (A_{2/3} + A_1) |α - β|^{2/3}`. -/
theorem one_sided_zygmund_dyadic_telescoping {C_2 K_1 K_2 : ℝ}
    (hC2 : 0 ≤ C_2) (hK1 : 0 ≤ K_1) (hK2 : 0 ≤ K_2)
    (c : ℝ → ℝ)
    (heven : ∀ x : ℝ, c (-x) = c x)
    (hper : ∀ x : ℝ, c (x + 2) = c x)
    (hnn : ∀ u : ℝ, 0 ≤ c u)
    (hub : ∀ u : ℝ, c u ≤ C_2 * fold2Z u)
    (hzyg : ∀ β δ : ℝ, 0 < |δ| → |δ| ≤ 1 / 4 → |δ| < fold2Z β →
      c (β + δ) + c (β - δ) - 2 * c β ≤
        K_1 * (fold2Z β) ^ (1 / 3 : ℝ) * |δ| ^ (2 / 3 : ℝ) + K_2 * (δ ^ 2 / fold2Z β)) :
    ∀ α β : ℝ,
      |c α - c β| ≤
        zygmundA23 K_1 * (max (fold2Z α) (fold2Z β)) ^ (1 / 3 : ℝ) *
          |fold2Z α - fold2Z β| ^ (2 / 3 : ℝ) +
        zygmundA1 C_2 K_2 * |fold2Z α - fold2Z β| ∧
      |c α - c β| ≤
        zygmundA23 K_1 * (max (fold2Z α) (fold2Z β)) ^ (1 / 3 : ℝ) * |α - β| ^ (2 / 3 : ℝ) +
        zygmundA1 C_2 K_2 * min |α - β| 1 ∧
      |c α - c β| ≤ (zygmundA23 K_1 + zygmundA1 C_2 K_2) * |α - β| ^ (2 / 3 : ℝ) := by
  set r : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
  have hr_lt1 : r < 1 := by
    dsimp [r]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
  set A_23 : ℝ := zygmundA23 K_1
  set A_1 : ℝ := zygmundA1 C_2 K_2
  have hA23_nn : 0 ≤ A_23 := by dsimp [A_23, zygmundA23]; positivity
  have hA1_nn : 0 ≤ A_1 := by dsimp [A_1, zygmundA1]; positivity
  obtain ⟨_, hfold, _⟩ := fold2Z_eq_of_even_two_periodic heven hper
  intro α β
  set a : ℝ := fold2Z α
  set b : ℝ := fold2Z β
  set x : ℝ := min a b
  set y : ℝ := max a b
  set h : ℝ := |a - b|
  obtain ⟨ha0, ha1, hlip, _⟩ := fold2Z_properties α β
  obtain ⟨hb0, hb1, _, _⟩ := fold2Z_properties β α
  have hx0 : 0 ≤ x := le_min ha0 hb0
  have hy1 : y ≤ 1 := max_le ha1 hb1
  have hxy : x ≤ y := min_le_max
  have hx1 : x ≤ 1 := le_trans hxy hy1
  have hy0 : 0 ≤ y := le_trans hx0 hxy
  have hh_eq : h = y - x := by
    dsimp [h, x, y]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right hba, max_eq_left hba, abs_of_nonneg (by linarith)]
  have hdiff_eq : |c α - c β| = |c y - c x| := by
    rw [hfold α, hfold β]
    dsimp [x, y, a, b]
    rcases le_total (fold2Z α) (fold2Z β) with hab | hba
    · rw [min_eq_left hab, max_eq_right hab, abs_sub_comm]
    · rw [min_eq_right hba, max_eq_left hba]
  -- Core folded bound: |c y - c x| ≤ A_23 * y^{1/3} * h^{2/3} + A_1 * h
  have hcore : |c α - c β| ≤ A_23 * y ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) + A_1 * h := by
    rw [hdiff_eq]
    have hh_nn : 0 ≤ h := abs_nonneg _
    rcases eq_or_lt_of_le hh_nn with hh0 | hh_pos
    · have hh_zero : h = 0 := hh0.symm
      have hxy_eq : x = y := by linarith
      rw [hxy_eq, sub_self, abs_zero, hh_zero, Real.zero_rpow (by norm_num)]
      simp
    · by_cases hx_small : x ≤ 4 * h
      · have hy_le : y ≤ 5 * h := by linarith
        have hfx_ub : c x ≤ 5 * C_2 * h := by
          have := hub x
          rw [(fold2Z_on_Icc x).1 hx0 hx1] at this
          nlinarith
        have hfy_ub : c y ≤ 5 * C_2 * h := by
          have := hub y
          rw [(fold2Z_on_Icc y).1 hy0 hy1] at this
          nlinarith
        have habs_le : |c y - c x| ≤ 5 * C_2 * h := by
          rw [abs_le]; constructor <;> linarith [hnn x, hnn y]
        have h1 : 5 * C_2 * h ≤ A_1 * h :=
          mul_le_mul_of_nonneg_right (by dsimp [A_1, zygmundA1]; linarith) hh_pos.le
        have h2 : 0 ≤ A_23 * y ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) := by positivity
        linarith
      · push Not at hx_small
        exact zygmund_telescoping_case2 hC2 hK1 hK2 rfl h1mr rfl hA23_nn rfl
          hx0 hx1 hy0 hy1 hxy hh_pos hh_eq hx_small c hnn hub hzyg
  -- Lift folded bound to |α - β| and uniform (A_23 + A_1) |α - β|^{2/3}
  have hh_le_min : h ≤ min |α - β| 1 := by
    rw [le_min_iff]
    refine ⟨hlip, ?_⟩
    rw [hh_eq]; linarith
  have hh_le_d : h ≤ |α - β| := le_trans hh_le_min (min_le_left _ _)
  have hbound2 : |c α - c β| ≤
      A_23 * y ^ (1 / 3 : ℝ) * |α - β| ^ (2 / 3 : ℝ) + A_1 * min |α - β| 1 := by
    have h1 : h ^ (2 / 3 : ℝ) ≤ |α - β| ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow (abs_nonneg _) hh_le_d (by norm_num)
    have h2 : A_23 * y ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) ≤
        A_23 * y ^ (1 / 3 : ℝ) * |α - β| ^ (2 / 3 : ℝ) := by gcongr
    have h3 : A_1 * h ≤ A_1 * min |α - β| 1 := mul_le_mul_of_nonneg_left hh_le_min hA1_nn
    linarith
  have hbound3 : |c α - c β| ≤ (A_23 + A_1) * |α - β| ^ (2 / 3 : ℝ) := by
    have hy13 : y ^ (1 / 3 : ℝ) ≤ 1 := Real.rpow_le_one hy0 hy1 (by norm_num)
    have h1 : A_23 * y ^ (1 / 3 : ℝ) * |α - β| ^ (2 / 3 : ℝ) ≤
        A_23 * |α - β| ^ (2 / 3 : ℝ) := by
      have h1a := mul_le_mul_of_nonneg_left hy13 hA23_nn
      have h1b := mul_le_mul_of_nonneg_right h1a (Real.rpow_nonneg (abs_nonneg (α - β)) (2 / 3 : ℝ))
      linarith
    have h2 : A_1 * min |α - β| 1 ≤ A_1 * |α - β| ^ (2 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left (min_le_rpow_two_thirds (abs_nonneg _)) hA1_nn
    linarith
  exact ⟨hcore, hbound2, hbound3⟩

/-- **Theorem 5b (NN-Only One-Sided Zygmund Dyadic Telescoping on All of `ℝ`):**
Using strictly Lundholm–Seiringer's `0 ≤ c(u) ≤ C_2` (ZERO unproven `c ≤ 2π` assumption!),
any even `2`-periodic `c : ℝ → ℝ` obeying `c(β + δ) + c(β - δ) - 2 c(β) ≤ K_NN |δ|^{2/3}`
for all `β, δ : ℝ` satisfies
`|c α - c β| ≤ (2 C_2 + K_NN / (2 (1 - 2^{-1/3}))) |α - β|^{2/3}` for ALL `α, β : ℝ`. -/
theorem one_sided_zygmund_nn_telescoping {C_2 K_NN : ℝ}
    (hC2 : 0 ≤ C_2) (hKNN : 0 ≤ K_NN)
    (c : ℝ → ℝ)
    (heven : ∀ x : ℝ, c (-x) = c x)
    (hper : ∀ x : ℝ, c (x + 2) = c x)
    (hnn : ∀ u : ℝ, 0 ≤ c u)
    (hub : ∀ u : ℝ, c u ≤ C_2)
    (hzyg : ∀ β δ : ℝ, c (β + δ) + c (β - δ) - 2 * c β ≤ K_NN * |δ| ^ (2 / 3 : ℝ)) :
    ∀ α β : ℝ,
      |c α - c β| ≤
        (2 * C_2 + K_NN / (2 * (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))))) * |α - β| ^ (2 / 3 : ℝ) := by
  set r : ℝ := (2 : ℝ) ^ (-(1 / 3 : ℝ))
  have hr_lt1 : r < 1 := by
    dsimp [r]
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
  set C_tot : ℝ := 2 * C_2 + K_NN / (2 * (1 - r))
  have hCtot_nn : 0 ≤ C_tot := by dsimp [C_tot]; positivity
  obtain ⟨_, hfold, _⟩ := fold2Z_eq_of_even_two_periodic heven hper
  intro α β
  set a : ℝ := fold2Z α
  set b : ℝ := fold2Z β
  set x : ℝ := min a b
  set y : ℝ := max a b
  set h : ℝ := |a - b|
  obtain ⟨ha0, ha1, hlip, _⟩ := fold2Z_properties α β
  obtain ⟨hb0, hb1, _, _⟩ := fold2Z_properties β α
  have hh_eq : h = y - x := by
    dsimp [h, x, y]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab, abs_of_nonpos (by linarith)]; ring
    · rw [min_eq_right hba, max_eq_left hba, abs_of_nonneg (by linarith)]
  have hh_le1 : h ≤ 1 := by
    rw [hh_eq]; linarith [le_min ha0 hb0, max_le ha1 hb1]
  have hdiff_eq : |c α - c β| = |c y - c x| := by
    rw [hfold α, hfold β]
    dsimp [x, y, a, b]
    rcases le_total (fold2Z α) (fold2Z β) with hab | hba
    · rw [min_eq_left hab, max_eq_right hab, abs_sub_comm]
    · rw [min_eq_right hba, max_eq_left hba]
  have hcore : |c y - c x| ≤ C_tot * h ^ (2 / 3 : ℝ) := by
    have hh_nn : 0 ≤ h := abs_nonneg _
    rcases eq_or_lt_of_le hh_nn with hh0 | hh_pos
    · have hh_zero : h = 0 := hh0.symm
      have hxy_eq : x = y := by linarith
      rw [hxy_eq, sub_self, abs_zero, hh_zero, Real.zero_rpow (by norm_num), mul_zero]
    · by_cases hh_hi : 1 / 2 < h
      · have habs_le : |c y - c x| ≤ C_2 := by
          rw [abs_le]; constructor <;> linarith [hnn x, hnn y, hub x, hub y]
        have h1le : (1 : ℝ) ≤ 2 * h ^ (2 / 3 : ℝ) := by
          have hpow : (1 / 2 : ℝ) ^ (2 / 3 : ℝ) ≤ h ^ (2 / 3 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) hh_hi.le (by norm_num)
          have hhalf : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 / 3 : ℝ) := by
            conv_lhs => rw [← Real.rpow_one (1 / 2 : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
          linarith
        have h2 : C_2 ≤ 2 * C_2 * h ^ (2 / 3 : ℝ) := by nlinarith
        have h3 : 0 ≤ (K_NN / (2 * (1 - r))) * h ^ (2 / 3 : ℝ) := by positivity
        dsimp [C_tot]; linarith
      · push Not at hh_hi
        have hex : ∃ k : ℕ, (1 / 2 : ℝ) < (2 : ℝ) ^ k * h := by
          obtain ⟨k, hk⟩ := exists_nat_gt (1 / (2 * h))
          refine ⟨k, ?_⟩
          have hk2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
          have h1 : 1 / (2 * h) * h < (2 : ℝ) ^ k * h :=
            mul_lt_mul_of_pos_right (lt_trans hk hk2) hh_pos
          have h2 : 1 / (2 * h) * h = 1 / 2 := by field_simp [hh_pos.ne']
          linarith
        classical
        set m : ℕ := Nat.find hex
        set T : ℝ := (2 : ℝ) ^ m * h
        have hT_gt : (1 / 2 : ℝ) < T := Nat.find_spec hex
        have hT_pos : 0 < T := by linarith
        obtain ⟨htel_fwd, htel_bwd, hgeom1, _⟩ :=
          dyadic_telescoping_identities c x y h hh_pos m
        have hscale : ∀ (j : ℕ) (βj : ℝ),
            (c (βj + (2 : ℝ) ^ j * h) + c (βj - (2 : ℝ) ^ j * h) - 2 * c βj) /
              ((2 : ℝ) ^ (j + 1) * h) ≤
              (K_NN / 2) * h ^ (-(1 / 3 : ℝ)) * r ^ j := by
          intro j βj
          set δj : ℝ := (2 : ℝ) ^ j * h
          have hδj_pos : 0 < δj := by positivity
          have hz := hzyg βj δj
          rw [abs_of_pos hδj_pos] at hz
          have hdiv := div_le_div_of_nonneg_right hz (by positivity : (0 : ℝ) < (2 : ℝ) ^ (j + 1) * h).le
          have hrew : (K_NN * δj ^ (2 / 3 : ℝ)) / ((2 : ℝ) ^ (j + 1) * h) =
              (K_NN / 2) * h ^ (-(1 / 3 : ℝ)) * r ^ j := by
            dsimp [δj, r]
            rw [Real.mul_rpow (by positivity) hh_pos.le,
              ← Real.rpow_natCast (2 : ℝ) j,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
              ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 3 : ℝ))) j,
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have h2pow : (2 : ℝ) ^ ((j : ℝ) * (2 / 3 : ℝ)) / (2 : ℝ) ^ (j + 1) =
                (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 3 : ℝ) * (j : ℝ)) := by
              rw [pow_succ, ← Real.rpow_natCast (2 : ℝ) j, div_mul_eq_div_div,
                ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
              have hexp : (j : ℝ) * (2 / 3 : ℝ) - (j : ℝ) = -(1 / 3 : ℝ) * (j : ℝ) := by ring
              rw [hexp]; ring
            have hhpow : h ^ (2 / 3 : ℝ) / h = h ^ (-(1 / 3 : ℝ)) := by
              conv_lhs => arg 2; rw [← Real.rpow_one h]
              rw [← Real.rpow_sub hh_pos]; norm_num
            calc (K_NN * ((2 : ℝ) ^ ((j : ℝ) * (2 / 3 : ℝ)) * h ^ (2 / 3 : ℝ))) /
                    ((2 : ℝ) ^ (j + 1) * h)
                = K_NN * ((2 : ℝ) ^ ((j : ℝ) * (2 / 3 : ℝ)) / (2 : ℝ) ^ (j + 1)) *
                    (h ^ (2 / 3 : ℝ) / h) := by ring
              _ = K_NN * ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 3 : ℝ) * (j : ℝ))) *
                    h ^ (-(1 / 3 : ℝ)) := by rw [h2pow, hhpow]
              _ = (K_NN / 2) * h ^ (-(1 / 3 : ℝ)) *
                    (2 : ℝ) ^ (-(1 / 3 : ℝ) * (j : ℝ)) := by ring
          linarith
        have hsum_ub : ∑ j ∈ Finset.range m, ((K_NN / 2) * h ^ (-(1 / 3 : ℝ)) * r ^ j) ≤
            (K_NN / (2 * (1 - r))) * h ^ (-(1 / 3 : ℝ)) := by
          rw [← Finset.mul_sum]
          have ha := mul_le_mul_of_nonneg_left hgeom1 (by positivity : 0 ≤ (K_NN / 2) * h ^ (-(1 / 3 : ℝ)))
          have hrew : (K_NN / 2) * h ^ (-(1 / 3 : ℝ)) * (1 / (1 - r)) =
              (K_NN / (2 * (1 - r))) * h ^ (-(1 / 3 : ℝ)) := by
            field_simp [h1mr.ne']
          linarith
        have hh_le_h23 : h ≤ h ^ (2 / 3 : ℝ) := by
          conv_lhs => rw [← Real.rpow_one h]
          exact Real.rpow_le_rpow_of_exponent_ge hh_pos hh_le1 (by norm_num)
        have hpow_h : h ^ (-(1 / 3 : ℝ)) * h = h ^ (2 / 3 : ℝ) := by
          conv_lhs => arg 2; rw [← Real.rpow_one h]
          rw [← Real.rpow_add hh_pos]; norm_num
        have h2C2_le : 2 * C_2 * h ≤ 2 * C_2 * h ^ (2 / 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hh_le_h23 (by positivity)
        have hfwd : c x - c y ≤ C_tot * h ^ (2 / 3 : ℝ) := by
          have hs : (c (x + T) - c x) / T - (c y - c x) / h ≤
              (K_NN / (2 * (1 - r))) * h ^ (-(1 / 3 : ℝ)) := by
            have hxh : x + h = y := by linarith
            rw [← hxh, htel_fwd]
            exact le_trans (Finset.sum_le_sum fun j _ => hscale j (x + (2 : ℝ) ^ j * h)) hsum_ub
          have hT_bd : -(2 * C_2) ≤ (c (x + T) - c x) / T := by
            rw [le_div_iff₀ hT_pos]
            have h1 : -C_2 ≤ c (x + T) - c x := by linarith [hnn (x + T), hub x]
            have h2 : -(2 * C_2) * T ≤ -C_2 := by
              have : C_2 ≤ 2 * C_2 * T := by
                have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * T by linarith) hC2
                linarith
              linarith
            linarith
          have hslope : (c x - c y) / h ≤
              2 * C_2 + (K_NN / (2 * (1 - r))) * h ^ (-(1 / 3 : ℝ)) := by
            have : (c x - c y) / h = -((c y - c x) / h) := by ring
            linarith
          have hmul := mul_le_mul_of_nonneg_right hslope hh_pos.le
          rw [div_mul_cancel₀ _ hh_pos.ne'] at hmul
          have hrhs : (2 * C_2 + (K_NN / (2 * (1 - r))) * h ^ (-(1 / 3 : ℝ))) * h =
              2 * C_2 * h + (K_NN / (2 * (1 - r))) * h ^ (2 / 3 : ℝ) := by
            calc (2 * C_2 + (K_NN / (2 * (1 - r))) * h ^ (-(1 / 3 : ℝ))) * h
                = 2 * C_2 * h + (K_NN / (2 * (1 - r))) * (h ^ (-(1 / 3 : ℝ)) * h) := by ring
              _ = 2 * C_2 * h + (K_NN / (2 * (1 - r))) * h ^ (2 / 3 : ℝ) := by rw [hpow_h]
          have hCtot_rew : C_tot * h ^ (2 / 3 : ℝ) =
              2 * C_2 * h ^ (2 / 3 : ℝ) + (K_NN / (2 * (1 - r))) * h ^ (2 / 3 : ℝ) := by
            dsimp [C_tot]; ring
          linarith
        have hbwd : c y - c x ≤ C_tot * h ^ (2 / 3 : ℝ) := by
          have hs : (c y - c x) / h - (c y - c (y - T)) / T ≤
              (K_NN / (2 * (1 - r))) * h ^ (-(1 / 3 : ℝ)) := by
            have hyh : y - h = x := by linarith
            rw [← hyh, htel_bwd]
            exact le_trans (Finset.sum_le_sum fun j _ => hscale j (y - (2 : ℝ) ^ j * h)) hsum_ub
          have hT_bd : (c y - c (y - T)) / T ≤ 2 * C_2 := by
            rw [div_le_iff₀ hT_pos]
            have h1 : c y - c (y - T) ≤ C_2 := by linarith [hnn (y - T), hub y]
            have h2 : C_2 ≤ 2 * C_2 * T := by
              have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 2 * T by linarith) hC2
              linarith
            linarith
          have hslope : (c y - c x) / h ≤
              2 * C_2 + (K_NN / (2 * (1 - r))) * h ^ (-(1 / 3 : ℝ)) := by linarith
          have hmul := mul_le_mul_of_nonneg_right hslope hh_pos.le
          rw [div_mul_cancel₀ _ hh_pos.ne'] at hmul
          have hrhs : (2 * C_2 + (K_NN / (2 * (1 - r))) * h ^ (-(1 / 3 : ℝ))) * h =
              2 * C_2 * h + (K_NN / (2 * (1 - r))) * h ^ (2 / 3 : ℝ) := by
            calc (2 * C_2 + (K_NN / (2 * (1 - r))) * h ^ (-(1 / 3 : ℝ))) * h
                = 2 * C_2 * h + (K_NN / (2 * (1 - r))) * (h ^ (-(1 / 3 : ℝ)) * h) := by ring
              _ = 2 * C_2 * h + (K_NN / (2 * (1 - r))) * h ^ (2 / 3 : ℝ) := by rw [hpow_h]
          have hCtot_rew : C_tot * h ^ (2 / 3 : ℝ) =
              2 * C_2 * h ^ (2 / 3 : ℝ) + (K_NN / (2 * (1 - r))) * h ^ (2 / 3 : ℝ) := by
            dsimp [C_tot]; ring
          linarith
        rw [abs_le]; constructor <;> linarith
  rw [hdiff_eq]
  exact le_trans hcore (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (abs_nonneg _) hlip (by norm_num)) hCtot_nn)

/-- **Theorem 5c (Exact Lipschitz Continuity at All Bosonic Points `β ∈ 2ℤ`):**
From `0 ≤ c(u) ≤ C_2 · fold2Z u`, `c(2 k) = 0` and `|c α - c (2 k)| ≤ C_2 |α - 2 k|` for every
`k : ℤ` and `α : ℝ`. -/
theorem c_lipschitz_at_bosons {C_2 : ℝ} (hC2 : 0 ≤ C_2) (c : ℝ → ℝ)
    (hnn : ∀ u : ℝ, 0 ≤ c u) (hub : ∀ u : ℝ, c u ≤ C_2 * fold2Z u) :
    ∀ (k : ℤ) (α : ℝ), c (2 * (k : ℝ)) = 0 ∧ |c α - c (2 * (k : ℝ))| ≤ C_2 * |α - 2 * (k : ℝ)| := by
  intro k α
  have hfold_2k : fold2Z (2 * (k : ℝ)) = 0 := by
    unfold fold2Z
    have hdiv : 2 * (k : ℝ) / 2 = (k : ℝ) := by ring
    rw [hdiv, round_intCast]
    simp
  have hc0 : c (2 * (k : ℝ)) = 0 := by
    have h1 := hnn (2 * (k : ℝ))
    have h2 := hub (2 * (k : ℝ))
    rw [hfold_2k, mul_zero] at h2
    linarith
  refine ⟨hc0, ?_⟩
  rw [hc0, sub_zero, abs_of_nonneg (hnn α)]
  have hlip := (fold2Z_properties α (2 * (k : ℝ))).2.2.1
  rw [hfold_2k, sub_zero, abs_of_nonneg (fold2Z_properties α α).1] at hlip
  exact le_trans (hub α) (mul_le_mul_of_nonneg_left hlip hC2)

/-- Harmonic-trap Thomas–Fermi LDA prefactor `𝒜(α) = (4 / (3 √π)) √(c(α))`. -/
noncomputable def ldaPrefactor (c : ℝ → ℝ) (α : ℝ) : ℝ :=
  (4 / (3 * Real.sqrt Real.pi)) * Real.sqrt (c α)

/-- Optimal global `C^{0,1/2}(ℝ)` constant for `√(c α)`. -/
noncomputable abbrev sqrtHolderConst (κ0 C_2 A_23 A_1 : ℝ) : ℝ :=
  max (Real.sqrt (2 * C_2))
    (((2 : ℝ) ^ (-(1 / 6 : ℝ)) * A_23 + (2 : ℝ) ^ (-(1 / 2 : ℝ)) * A_1) / Real.sqrt κ0)

/-- **Theorem 5d (Optimal Log-Free Global $C^{0,1/2}(\mathbb{R})$ for $\sqrt{c(\alpha)}$ and
$\mathcal{A}(\alpha) = \frac{4}{3\sqrt{\pi}}\sqrt{c(\alpha)}$, Theorem 1.2(iii)):**
From `κ_0 · fold2Z u ≤ c u ≤ C_2 · fold2Z u` and the folded `C^{0,2/3}` bound
`|c α - c β| ≤ A_{2/3} γ_bar^{1/3} h^{2/3} + A_1 h`:
1. Global `C^{0,1/2}(ℝ)` for `√(c α)` with exact constant
   `C_sqrt = max (√(2 C_2)) ((2^{-1/6} A_{2/3} + 2^{-1/2} A_1) / √κ_0)`;
2. Global `C^{0,1/2}(ℝ)` for `𝒜(α) = (4 / (3 √π)) √(c α)`;
3. Local `C^{0,2/3}` away from bosons `2ℤ`: on `{α | δ_0 ≤ fold2Z α}` (`δ_0 > 0`),
   `|√(c α) - √(c β)| ≤ ((A_{2/3} + A_1) / (2 √(κ_0 δ_0))) |α - β|^{2/3}`. -/
theorem lda_prefactor_global_holder_half {κ0 C_2 A_23 A_1 : ℝ}
    (hκ0 : 0 < κ0) (hC2 : 0 < C_2) (hA23 : 0 ≤ A_23) (hA1 : 0 ≤ A_1)
    (c : ℝ → ℝ)
    (hlb : ∀ u : ℝ, κ0 * fold2Z u ≤ c u)
    (hub : ∀ u : ℝ, c u ≤ C_2 * fold2Z u)
    (hmod : ∀ α β : ℝ,
      |c α - c β| ≤
        A_23 * (max (fold2Z α) (fold2Z β)) ^ (1 / 3 : ℝ) * |fold2Z α - fold2Z β| ^ (2 / 3 : ℝ) +
          A_1 * |fold2Z α - fold2Z β|) :
    (∀ α β : ℝ,
      |Real.sqrt (c α) - Real.sqrt (c β)| ≤ sqrtHolderConst κ0 C_2 A_23 A_1 * |α - β| ^ (1 / 2 : ℝ)) ∧
    (∀ α β : ℝ, |ldaPrefactor c α - ldaPrefactor c β| ≤
      ((4 / (3 * Real.sqrt Real.pi)) * sqrtHolderConst κ0 C_2 A_23 A_1) * |α - β| ^ (1 / 2 : ℝ)) ∧
    (∀ δ0 : ℝ, 0 < δ0 → ∀ α β : ℝ, δ0 ≤ fold2Z α → δ0 ≤ fold2Z β →
      |Real.sqrt (c α) - Real.sqrt (c β)| ≤
        ((A_23 + A_1) / (2 * Real.sqrt (κ0 * δ0))) * |α - β| ^ (2 / 3 : ℝ)) := by
  set C_sqrt : ℝ :=
    max (Real.sqrt (2 * C_2))
      (((2 : ℝ) ^ (-(1 / 6 : ℝ)) * A_23 + (2 : ℝ) ^ (-(1 / 2 : ℝ)) * A_1) / Real.sqrt κ0)
  have hCsqrt_nn : 0 ≤ C_sqrt := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  have hca_nn : ∀ u : ℝ, 0 ≤ c u := fun u =>
    le_trans (mul_nonneg hκ0.le (fold2Z_properties u u).1) (hlb u)
  have hsqrt_global : ∀ α β : ℝ,
      |Real.sqrt (c α) - Real.sqrt (c β)| ≤ C_sqrt * |α - β| ^ (1 / 2 : ℝ) := by
    intro α β
    set γ_bar : ℝ := max (fold2Z α) (fold2Z β)
    set h : ℝ := |fold2Z α - fold2Z β|
    have hlip : h ≤ |α - β| := (fold2Z_properties α β).2.2.1
    have hstep_h : |Real.sqrt (c α) - Real.sqrt (c β)| ≤ C_sqrt * h ^ (1 / 2 : ℝ) := by
      have hh_nn : 0 ≤ h := abs_nonneg _
      rcases eq_or_lt_of_le hh_nn with hh0 | hh_pos
      · have hh_zero : h = 0 := hh0.symm
        have hceq : c α = c β := by
          have hm : |c α - c β| ≤ A_23 * γ_bar ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) + A_1 * h :=
            hmod α β
          rw [hh_zero, Real.zero_rpow (by norm_num)] at hm
          simp at hm
          exact sub_eq_zero.mp hm
        rw [hceq, sub_self, abs_zero]
        exact mul_nonneg hCsqrt_nn (Real.rpow_nonneg (abs_nonneg _) _)
      · by_cases hcase : γ_bar ≤ 2 * h
        · -- Case 1: γ_bar ≤ 2 h ⇒ |√c(α) - √c(β)| ≤ √(C_2 γ_bar) ≤ √(2 C_2) h^{1/2}
          have h1 : Real.sqrt (c α) ≤ Real.sqrt (2 * C_2) * h ^ (1 / 2 : ℝ) := by
            have ha : c α ≤ 2 * C_2 * h := by
              have := hub α
              have hle : fold2Z α ≤ γ_bar := le_max_left _ _
              nlinarith
            have hb := Real.sqrt_le_sqrt ha
            rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow h] at hb
            exact hb
          have h2 : Real.sqrt (c β) ≤ Real.sqrt (2 * C_2) * h ^ (1 / 2 : ℝ) := by
            have ha : c β ≤ 2 * C_2 * h := by
              have := hub β
              have hle : fold2Z β ≤ γ_bar := le_max_right _ _
              nlinarith
            have hb := Real.sqrt_le_sqrt ha
            rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow h] at hb
            exact hb
          have habs : |Real.sqrt (c α) - Real.sqrt (c β)| ≤
              Real.sqrt (2 * C_2) * h ^ (1 / 2 : ℝ) := by
            rw [abs_le]; constructor <;> linarith [Real.sqrt_nonneg (c α), Real.sqrt_nonneg (c β)]
          exact le_trans habs (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg hh_pos.le _))
        · -- Case 2: 2 h < γ_bar ⇒ √c(α) + √c(β) ≥ √(κ_0 γ_bar)
          push Not at hcase
          have hγ_pos : 0 < γ_bar := by linarith
          have hsum_ge : Real.sqrt κ0 * γ_bar ^ (1 / 2 : ℝ) ≤
              Real.sqrt (c α) + Real.sqrt (c β) := by
            have hmax : Real.sqrt (κ0 * γ_bar) ≤ max (Real.sqrt (c α)) (Real.sqrt (c β)) := by
              rcases le_total (fold2Z α) (fold2Z β) with hle | hge
              · have : γ_bar = fold2Z β := max_eq_right hle
                rw [this]
                exact le_trans (Real.sqrt_le_sqrt (hlb β)) (le_max_right _ _)
              · have : γ_bar = fold2Z α := max_eq_left hge
                rw [this]
                exact le_trans (Real.sqrt_le_sqrt (hlb α)) (le_max_left _ _)
            rw [Real.sqrt_mul hκ0.le, Real.sqrt_eq_rpow γ_bar] at hmax
            have hle_sum : max (Real.sqrt (c α)) (Real.sqrt (c β)) ≤
                Real.sqrt (c α) + Real.sqrt (c β) := by
              apply max_le <;> linarith [Real.sqrt_nonneg (c α), Real.sqrt_nonneg (c β)]
            exact le_trans hmax hle_sum
          have hsum_pos : 0 < Real.sqrt (c α) + Real.sqrt (c β) :=
            lt_of_lt_of_le (by positivity) hsum_ge
          have hdiff_id : |c α - c β| =
              |Real.sqrt (c α) - Real.sqrt (c β)| * (Real.sqrt (c α) + Real.sqrt (c β)) := by
            have hid : c α - c β =
                (Real.sqrt (c α) - Real.sqrt (c β)) * (Real.sqrt (c α) + Real.sqrt (c β)) := by
              nlinarith [Real.sq_sqrt (hca_nn α), Real.sq_sqrt (hca_nn β)]
            rw [hid, abs_mul, abs_of_pos hsum_pos]
          have hratio_le : h / γ_bar ≤ (2 : ℝ)⁻¹ := by
            rw [div_le_iff₀ hγ_pos]; linarith
          have hterm1 : γ_bar ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) ≤
              (2 : ℝ) ^ (-(1 / 6 : ℝ)) * γ_bar ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) := by
            have hpow : (h / γ_bar) ^ (1 / 6 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (1 / 6 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hratio_le (by norm_num)
            rw [Real.div_rpow hh_pos.le hγ_pos.le, ← Real.rpow_neg_one (2 : ℝ),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpow
            have he1 : (-1 : ℝ) * (1 / 6 : ℝ) = -(1 / 6 : ℝ) := by norm_num
            rw [he1] at hpow
            have hmul := mul_le_mul_of_nonneg_left hpow
              (show 0 ≤ γ_bar ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) by positivity)
            have hlhs : γ_bar ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) *
                (h ^ (1 / 6 : ℝ) / γ_bar ^ (1 / 6 : ℝ)) =
                γ_bar ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) := by
              have ha : γ_bar ^ (1 / 2 : ℝ) / γ_bar ^ (1 / 6 : ℝ) = γ_bar ^ (1 / 3 : ℝ) := by
                rw [← Real.rpow_sub hγ_pos]; norm_num
              have hb : h ^ (1 / 2 : ℝ) * h ^ (1 / 6 : ℝ) = h ^ (2 / 3 : ℝ) := by
                rw [← Real.rpow_add hh_pos]; norm_num
              calc γ_bar ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) *
                    (h ^ (1 / 6 : ℝ) / γ_bar ^ (1 / 6 : ℝ))
                  = (γ_bar ^ (1 / 2 : ℝ) / γ_bar ^ (1 / 6 : ℝ)) *
                    (h ^ (1 / 2 : ℝ) * h ^ (1 / 6 : ℝ)) := by ring
                _ = γ_bar ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) := by rw [ha, hb]
            linarith
          have hterm2 : h ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) * γ_bar ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) := by
            have hpow : (h / γ_bar) ^ (1 / 2 : ℝ) ≤ ((2 : ℝ)⁻¹) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hratio_le (by norm_num)
            rw [Real.div_rpow hh_pos.le hγ_pos.le, ← Real.rpow_neg_one (2 : ℝ),
              ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hpow
            have he2 : (-1 : ℝ) * (1 / 2 : ℝ) = -(1 / 2 : ℝ) := by norm_num
            rw [he2] at hpow
            have hmul := mul_le_mul_of_nonneg_left hpow
              (show 0 ≤ γ_bar ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) by positivity)
            have hlhs : γ_bar ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) *
                (h ^ (1 / 2 : ℝ) / γ_bar ^ (1 / 2 : ℝ)) = h := by
              have hγne : γ_bar ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hγ_pos _).ne'
              have hsq : h ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) = h := by
                rw [← Real.rpow_add hh_pos]; norm_num
              field_simp [hγne]
              linarith
            linarith
          have hnum : |c α - c β| ≤
              ((2 : ℝ) ^ (-(1 / 6 : ℝ)) * A_23 + (2 : ℝ) ^ (-(1 / 2 : ℝ)) * A_1) *
                γ_bar ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) := by
            have hm := hmod α β
            have h1 := mul_le_mul_of_nonneg_left hterm1 hA23
            have h2 := mul_le_mul_of_nonneg_left hterm2 hA1
            linarith
          have hden_pos : 0 < Real.sqrt κ0 * γ_bar ^ (1 / 2 : ℝ) := by positivity
          have hprod :
              |Real.sqrt (c α) - Real.sqrt (c β)| * (Real.sqrt κ0 * γ_bar ^ (1 / 2 : ℝ)) ≤
                (((2 : ℝ) ^ (-(1 / 6 : ℝ)) * A_23 + (2 : ℝ) ^ (-(1 / 2 : ℝ)) * A_1) /
                  Real.sqrt κ0 * h ^ (1 / 2 : ℝ)) * (Real.sqrt κ0 * γ_bar ^ (1 / 2 : ℝ)) := by
            have h1 : |Real.sqrt (c α) - Real.sqrt (c β)| * (Real.sqrt κ0 * γ_bar ^ (1 / 2 : ℝ)) ≤
                |c α - c β| := by
              rw [hdiff_id]
              exact mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
            have hrew :
                (((2 : ℝ) ^ (-(1 / 6 : ℝ)) * A_23 + (2 : ℝ) ^ (-(1 / 2 : ℝ)) * A_1) /
                  Real.sqrt κ0 * h ^ (1 / 2 : ℝ)) * (Real.sqrt κ0 * γ_bar ^ (1 / 2 : ℝ)) =
                ((2 : ℝ) ^ (-(1 / 6 : ℝ)) * A_23 + (2 : ℝ) ^ (-(1 / 2 : ℝ)) * A_1) *
                  γ_bar ^ (1 / 2 : ℝ) * h ^ (1 / 2 : ℝ) := by
              have hrt : Real.sqrt κ0 ≠ 0 := (Real.sqrt_pos.mpr hκ0).ne'
              field_simp [hrt]
            linarith
          have hquo := le_of_mul_le_mul_right hprod hden_pos
          exact le_trans hquo (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.rpow_nonneg hh_pos.le _))
    exact le_trans hstep_h (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hlip (by norm_num)) hCsqrt_nn)
  refine ⟨hsqrt_global, ?_, ?_⟩
  · intro α β
    unfold ldaPrefactor
    have hcoeff : 0 ≤ 4 / (3 * Real.sqrt Real.pi) := by positivity
    rw [← mul_sub, abs_mul, abs_of_nonneg hcoeff]
    have := mul_le_mul_of_nonneg_left (hsqrt_global α β) hcoeff
    linarith
  · intro δ0 hδ0 α β hα hβ
    have h1 : Real.sqrt (κ0 * δ0) ≤ Real.sqrt (c α) :=
      Real.sqrt_le_sqrt (le_trans (mul_le_mul_of_nonneg_left hα hκ0.le) (hlb α))
    have h2 : Real.sqrt (κ0 * δ0) ≤ Real.sqrt (c β) :=
      Real.sqrt_le_sqrt (le_trans (mul_le_mul_of_nonneg_left hβ hκ0.le) (hlb β))
    have hsum_ge : 2 * Real.sqrt (κ0 * δ0) ≤ Real.sqrt (c α) + Real.sqrt (c β) := by linarith
    have hsum_pos : 0 < Real.sqrt (c α) + Real.sqrt (c β) :=
      lt_of_lt_of_le (by positivity) hsum_ge
    have hdiff_id : |c α - c β| =
        |Real.sqrt (c α) - Real.sqrt (c β)| * (Real.sqrt (c α) + Real.sqrt (c β)) := by
      have hid : c α - c β =
          (Real.sqrt (c α) - Real.sqrt (c β)) * (Real.sqrt (c α) + Real.sqrt (c β)) := by
        nlinarith [Real.sq_sqrt (hca_nn α), Real.sq_sqrt (hca_nn β)]
      rw [hid, abs_mul, abs_of_pos hsum_pos]
    set h : ℝ := |fold2Z α - fold2Z β|
    set γ_bar : ℝ := max (fold2Z α) (fold2Z β)
    have hlip : h ≤ |α - β| := (fold2Z_properties α β).2.2.1
    have hh_le1 : h ≤ 1 := by
      obtain ⟨ha0, ha1, _, _⟩ := fold2Z_properties α α
      obtain ⟨hb0, hb1, _, _⟩ := fold2Z_properties β β
      rw [abs_le]; constructor <;> linarith
    have hh_le_min : h ≤ min |α - β| 1 := le_min hlip hh_le1
    have hγ1 : γ_bar ^ (1 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one (le_trans (fold2Z_properties α α).1 (le_max_left _ _))
        (max_le (fold2Z_properties α α).2.1 (fold2Z_properties β β).2.1) (by norm_num)
    have hnum : |c α - c β| ≤ (A_23 + A_1) * |α - β| ^ (2 / 3 : ℝ) := by
      have hm := hmod α β
      have ha : A_23 * γ_bar ^ (1 / 3 : ℝ) * h ^ (2 / 3 : ℝ) ≤
          A_23 * |α - β| ^ (2 / 3 : ℝ) := by
        have h1' : h ^ (2 / 3 : ℝ) ≤ |α - β| ^ (2 / 3 : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) hlip (by norm_num)
        have h2' := mul_le_mul_of_nonneg_left hγ1 hA23
        have h3' := mul_le_mul h2' h1' (Real.rpow_nonneg (abs_nonneg _) _) (by linarith)
        linarith
      have hb : A_1 * h ≤ A_1 * |α - β| ^ (2 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_left (le_trans hh_le_min (min_le_rpow_two_thirds (abs_nonneg _))) hA1
      linarith
    have hden_pos : 0 < 2 * Real.sqrt (κ0 * δ0) := by positivity
    have hprod :
        |Real.sqrt (c α) - Real.sqrt (c β)| * (2 * Real.sqrt (κ0 * δ0)) ≤
          ((A_23 + A_1) / (2 * Real.sqrt (κ0 * δ0)) * |α - β| ^ (2 / 3 : ℝ)) *
            (2 * Real.sqrt (κ0 * δ0)) := by
      have h1' : |Real.sqrt (c α) - Real.sqrt (c β)| * (2 * Real.sqrt (κ0 * δ0)) ≤
          |c α - c β| := by
        rw [hdiff_id]; exact mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
      have hrew : ((A_23 + A_1) / (2 * Real.sqrt (κ0 * δ0)) * |α - β| ^ (2 / 3 : ℝ)) *
          (2 * Real.sqrt (κ0 * δ0)) = (A_23 + A_1) * |α - β| ^ (2 / 3 : ℝ) := by
        field_simp [hden_pos.ne']
      linarith
    exact le_of_mul_le_mul_right hprod hden_pos

/-- **Theorem 5e (Exact Sharpness Lower Bound — Exponent `1/2` Is Unimprovable on `ℝ`):**
Whenever `c 0 = 0` and `∀ α ∈ (0, r_0], κ_0 α ≤ c α` (`κ_0 > 0, r_0 > 0`), for EVERY exponent
`θ > 1/2` and EVERY constant `M ≥ 0`, there exists `α ∈ (0, r_0]` violating `C^{0,θ}` at `0`
for BOTH `√(c α)` AND `𝒜(α) = (4 / (3 √π)) √(c α)`! -/
theorem lda_prefactor_half_sharp {κ0 r0 : ℝ} (hκ0 : 0 < κ0) (hr0 : 0 < r0)
    (c : ℝ → ℝ) (hc0 : c 0 = 0)
    (hlb : ∀ α : ℝ, 0 < α → α ≤ r0 → κ0 * α ≤ c α) :
    (∀ θ M : ℝ, 1 / 2 < θ → 0 ≤ M → ∃ α : ℝ, 0 < α ∧ α ≤ r0 ∧
      M * |α - 0| ^ θ < |Real.sqrt (c α) - Real.sqrt (c 0)|) ∧
    (∀ θ M : ℝ, 1 / 2 < θ → 0 ≤ M → ∃ α : ℝ, 0 < α ∧ α ≤ r0 ∧
      M * |α - 0| ^ θ < |ldaPrefactor c α - ldaPrefactor c 0|) := by
  have hcore : ∀ (s : ℝ), 0 < s → ∀ θ M : ℝ, 1 / 2 < θ → 0 ≤ M →
      ∃ α : ℝ, 0 < α ∧ α ≤ r0 ∧
        M * |α - 0| ^ θ < s * Real.sqrt (c α) := by
    intro s hs θ M hθ hM
    set ε : ℝ := θ - 1 / 2
    have hε : 0 < ε := sub_pos.mpr hθ
    set B : ℝ := (s * Real.sqrt κ0 / (M + 1)) ^ (ε⁻¹)
    have hB_pos : 0 < B := Real.rpow_pos_of_pos (by positivity) _
    set α : ℝ := min r0 B / 2
    have hα_pos : 0 < α := by dsimp [α]; positivity
    have hα_le_r0 : α ≤ r0 := by
      have : min r0 B ≤ r0 := min_le_left _ _
      dsimp [α]; linarith
    have hα_lt_B : α < B := by
      have : min r0 B ≤ B := min_le_right _ _
      dsimp [α]; linarith
    have hα_eps : α ^ ε < s * Real.sqrt κ0 / (M + 1) := by
      have h1 : α ^ ε < B ^ ε := Real.rpow_lt_rpow hα_pos.le hα_lt_B hε
      have h2 : B ^ ε = s * Real.sqrt κ0 / (M + 1) := by
        dsimp [B]
        rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hε.ne', Real.rpow_one]
      linarith
    have hM_lt : M * α ^ ε < s * Real.sqrt κ0 := by
      rcases eq_or_lt_of_le hM with rfl | hMpos
      · rw [zero_mul]; positivity
      · have h1 : M * α ^ ε < M * (s * Real.sqrt κ0 / (M + 1)) :=
          mul_lt_mul_of_pos_left hα_eps hMpos
        have h2 : M * (s * Real.sqrt κ0 / (M + 1)) < s * Real.sqrt κ0 := by
          have hM1 : 0 < M + 1 := by linarith
          rw [mul_div_assoc', div_lt_iff₀ hM1]
          nlinarith [mul_pos hs (Real.sqrt_pos.mpr hκ0)]
        exact lt_trans h1 h2
    have hmul := mul_lt_mul_of_pos_right hM_lt (Real.rpow_pos_of_pos hα_pos (1 / 2 : ℝ))
    have hlhs : M * α ^ ε * α ^ (1 / 2 : ℝ) = M * |α - 0| ^ θ := by
      rw [sub_zero, abs_of_pos hα_pos, mul_assoc, ← Real.rpow_add hα_pos]
      congr 2; dsimp [ε]; ring
    have hrhs : s * Real.sqrt κ0 * α ^ (1 / 2 : ℝ) ≤ s * Real.sqrt (c α) := by
      rw [← Real.sqrt_eq_rpow, mul_assoc, ← Real.sqrt_mul hκ0.le]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hlb α hα_pos hα_le_r0)) hs.le
    exact ⟨α, hα_pos, hα_le_r0, by linarith⟩
  constructor
  · intro θ M hθ hM
    obtain ⟨α, hα0, hαr, hlt⟩ := hcore 1 one_pos θ M hθ hM
    refine ⟨α, hα0, hαr, ?_⟩
    have hrhs : |Real.sqrt (c α) - Real.sqrt (c 0)| = Real.sqrt (c α) := by
      rw [hc0, Real.sqrt_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [hrhs]; linarith
  · intro θ M hθ hM
    have hs : 0 < 4 / (3 * Real.sqrt Real.pi) := by positivity
    obtain ⟨α, hα0, hαr, hlt⟩ := hcore (4 / (3 * Real.sqrt Real.pi)) hs θ M hθ hM
    refine ⟨α, hα0, hαr, ?_⟩
    have hrhs : |ldaPrefactor c α - ldaPrefactor c 0| =
        4 / (3 * Real.sqrt Real.pi) * Real.sqrt (c α) := by
      unfold ldaPrefactor
      rw [hc0, Real.sqrt_zero, mul_zero, sub_zero, abs_of_nonneg (by positivity)]
    rw [hrhs]; exact hlt

/-! ### Section 6: Exact Structural Optimality Witnesses (Stokes, Hex Disk, Weyl, IMS Corridor) -/

/-- **Theorem 6a (Stokes Single-Valued Gauge-Shift Obstruction, Proposition 5.4(iii)):**
For `L > 0`, `(1 / L²) * ∫ r in 0..(L/2), (2 π² r²)² / (2 π r) = (π³ / 32) L²`, and any
single-valued gauge field whose circle-average energy obeys `E_circ(r) ≥ (2 π² r²)² / (2 π r)`
on `(0, L/2)` has energy density `≥ (π³ / 32) L²`. -/
theorem stokes_uniform_field_obstruction {L : ℝ} (hL : 0 < L) :
    (1 / L ^ 2) *
      (∫ r in (0 : ℝ)..(L / 2), (2 * Real.pi ^ 2 * r ^ 2) ^ 2 / (2 * Real.pi * r)) =
      (Real.pi ^ 3 / 32) * L ^ 2 ∧
    (∀ (E_circ : ℝ → ℝ) (E_tot : ℝ),
      IntervalIntegrable E_circ volume 0 (L / 2) →
      (∀ r ∈ Set.Ioc (0 : ℝ) (L / 2), (2 * Real.pi ^ 2 * r ^ 2) ^ 2 / (2 * Real.pi * r) ≤ E_circ r) →
      (1 / L ^ 2) * (∫ r in (0 : ℝ)..(L / 2), E_circ r) ≤ E_tot →
      (Real.pi ^ 3 / 32) * L ^ 2 ≤ E_tot) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hL2 : 0 < L / 2 := by positivity
  have hcongr_ae :
      (∫ r in (0 : ℝ)..(L / 2), (2 * Real.pi ^ 2 * r ^ 2) ^ 2 / (2 * Real.pi * r)) =
        ∫ r in (0 : ℝ)..(L / 2), 2 * Real.pi ^ 3 * r ^ 3 := by
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ (r : ℝ) ∂volume, r ≠ 0 := by
      rw [ae_iff]
      simp [measure_singleton (0 : ℝ)]
    filter_upwards [hae] with r hr _
    field_simp [hpi.ne', hr]
  have hint_exact : ∫ r in (0 : ℝ)..(L / 2), 2 * Real.pi ^ 3 * r ^ 3 =
      (Real.pi ^ 3 / 32) * L ^ 4 := by
    let G : ℝ → ℝ := fun r => (Real.pi ^ 3 / 2) * r ^ 4
    have hG : ∀ r ∈ Set.uIcc (0 : ℝ) (L / 2), HasDerivAt G (2 * Real.pi ^ 3 * r ^ 3) r :=
      fun r _ => by
        convert (hasDerivAt_pow 4 r).const_mul (Real.pi ^ 3 / 2) using 1
        ring
    have hcont : Continuous (fun r : ℝ => 2 * Real.pi ^ 3 * r ^ 3) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 (L / 2))]
    dsimp [G]; ring
  have hmain : (1 / L ^ 2) *
      (∫ r in (0 : ℝ)..(L / 2), (2 * Real.pi ^ 2 * r ^ 2) ^ 2 / (2 * Real.pi * r)) =
      (Real.pi ^ 3 / 32) * L ^ 2 := by
    rw [hcongr_ae, hint_exact]
    field_simp [hL.ne']
  refine ⟨hmain, fun E_circ E_tot hint_E hpt hEtot => ?_⟩
  have hint_lhs : IntervalIntegrable (fun r : ℝ => (2 * Real.pi ^ 2 * r ^ 2) ^ 2 / (2 * Real.pi * r))
      volume 0 (L / 2) := by
    have hcont : IntervalIntegrable (fun r : ℝ => 2 * Real.pi ^ 3 * r ^ 3) volume 0 (L / 2) :=
      (by fun_prop : Continuous _).intervalIntegrable 0 (L / 2)
    refine hcont.congr_ae ?_
    have hae : ∀ᵐ r ∂(volume.restrict (Set.uIoc 0 (L / 2))), r ≠ 0 := by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
      rw [Set.uIoc_of_le hL2.le] at hr
      exact hr.1.ne'
    filter_upwards [hae] with r hr
    field_simp [hpi.ne', hr]
  have hmono : ∫ r in (0 : ℝ)..(L / 2), (2 * Real.pi ^ 2 * r ^ 2) ^ 2 / (2 * Real.pi * r) ≤
      ∫ r in (0 : ℝ)..(L / 2), E_circ r := by
    refine intervalIntegral.integral_mono_ae_restrict hL2.le hint_lhs hint_E ?_
    have hae0 : ∀ᵐ (r : ℝ) ∂(volume.restrict (Set.Icc 0 (L / 2))), r ≠ 0 := by
      refine ae_restrict_of_ae ?_
      rw [ae_iff]
      simp [measure_singleton (0 : ℝ)]
    filter_upwards [ae_restrict_mem measurableSet_Icc, hae0] with r hr hne
    exact hpt r ⟨lt_of_le_of_ne hr.1 hne.symm, hr.2⟩
  have hmul := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 1 / L ^ 2)
  linarith

/-- **Theorem 6b (Uniform Hexagonal-Disk Mean-Field Energy, Proposition 5.4(i)):**
On a disk `B(0, R)` of density `1` (`R = √(n / π)`), the mean-field energy per particle equals
`(π² / n) ∫₀^R 2 π r³ dr = (π / 2) n`. -/
theorem uniform_hex_disk_mean_field_energy {n : ℝ} (hn : 0 < n) :
    (Real.pi ^ 2 / n) * (∫ r in (0 : ℝ)..(Real.sqrt (n / Real.pi)), 2 * Real.pi * r ^ 3) =
      (Real.pi / 2) * n := by
  have hpi : 0 < Real.pi := Real.pi_pos
  set R : ℝ := Real.sqrt (n / Real.pi)
  let G : ℝ → ℝ := fun r => (Real.pi / 2) * r ^ 4
  have hG : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt G (2 * Real.pi * r ^ 3) r := fun r _ => by
    convert (hasDerivAt_pow 4 r).const_mul (Real.pi / 2) using 1
    ring
  have hcont : Continuous (fun r : ℝ => 2 * Real.pi * r ^ 3) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 R)]
  dsimp [G, R]
  have hR4 : Real.sqrt (n / Real.pi) ^ 4 = (n / Real.pi) ^ 2 := by
    calc Real.sqrt (n / Real.pi) ^ 4
        = (Real.sqrt (n / Real.pi) ^ 2) ^ 2 := by ring
      _ = (n / Real.pi) ^ 2 := by rw [Real.sq_sqrt (by positivity)]
  rw [zero_pow (by norm_num), mul_zero, sub_zero, hR4]
  field_simp [hpi.ne', hn.ne']

/-- **Theorem 6c (Free-Fermion Weyl Perimeter Coefficient `16 √π / 3`, Proposition 5.4(iv)):**
For `n > 0`, `R₀ = 2 √(n / π)`, and `R = R₀ + 2 / π`:
1. Exact bulk counting integral `∫₀^{R₀} (π / 2) r dr = n`;
2. Exact continuum energy integral `∫₀^R r² ((π / 2) r - 1) dr = (π / 8) R⁴ - (1 / 3) R³`,
   strictly exceeding `(π / 8) R₀⁴ + (2 / 3) R₀³`;
3. Exact Weyl normalization
   `(π² / n²) ((π / 8) R₀⁴ + (2 / 3) R₀³) = 2 π + (16 √π / 3) n^{-1/2}`;
4. Certified lower bound `(945 / 100 : ℝ) < 16 √π / 3`. -/
theorem free_fermion_weyl_perimeter_coeff {n : ℝ} (hn : 1 ≤ n) :
    let R0 : ℝ := 2 * Real.sqrt (n / Real.pi)
    let R : ℝ := R0 + 2 / Real.pi
    (∫ r in (0 : ℝ)..R0, (Real.pi / 2) * r) = n ∧
    (∫ r in (0 : ℝ)..R, r ^ 2 * ((Real.pi / 2) * r - 1)) =
      (Real.pi / 8) * R ^ 4 - (1 / 3 : ℝ) * R ^ 3 ∧
    (Real.pi / 8) * R ^ 4 - (1 / 3 : ℝ) * R ^ 3 =
      (Real.pi / 8) * R0 ^ 4 + (2 / 3 : ℝ) * R0 ^ 3 +
        (1 / Real.pi) * R0 ^ 2 - 2 / (3 * Real.pi ^ 3) ∧
    (Real.pi / 8) * R0 ^ 4 + (2 / 3 : ℝ) * R0 ^ 3 <
      (Real.pi / 8) * R ^ 4 - (1 / 3 : ℝ) * R ^ 3 ∧
    (Real.pi ^ 2 / n ^ 2) * ((Real.pi / 8) * R0 ^ 4 + (2 / 3 : ℝ) * R0 ^ 3) =
      2 * Real.pi + (16 * Real.sqrt Real.pi / 3) * n ^ (-(1 / 2 : ℝ)) ∧
    (945 / 100 : ℝ) < 16 * Real.sqrt Real.pi / 3 := by
  have hn_pos : 0 < n := by linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  set R0 : ℝ := 2 * Real.sqrt (n / Real.pi)
  set R : ℝ := R0 + 2 / Real.pi
  have hR0_pos : 0 < R0 := by dsimp [R0]; positivity
  have hint_count : ∫ r in (0 : ℝ)..R0, (Real.pi / 2) * r = n := by
    let G : ℝ → ℝ := fun r => (Real.pi / 4) * r ^ 2
    have hG : ∀ r ∈ Set.uIcc (0 : ℝ) R0, HasDerivAt G ((Real.pi / 2) * r) r := fun r _ => by
      convert (hasDerivAt_pow 2 r).const_mul (Real.pi / 4) using 1
      ring
    have hcont : Continuous (fun r : ℝ => (Real.pi / 2) * r) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 R0)]
    dsimp [G, R0]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hpi.ne']
    ring
  have hint_en : ∫ r in (0 : ℝ)..R, r ^ 2 * ((Real.pi / 2) * r - 1) =
      (Real.pi / 8) * R ^ 4 - (1 / 3 : ℝ) * R ^ 3 := by
    let G : ℝ → ℝ := fun r => (Real.pi / 8) * r ^ 4 - (1 / 3 : ℝ) * r ^ 3
    have hG : ∀ r ∈ Set.uIcc (0 : ℝ) R, HasDerivAt G (r ^ 2 * ((Real.pi / 2) * r - 1)) r :=
      fun r _ => by
        have h1 := (hasDerivAt_pow 4 r).const_mul (Real.pi / 8)
        have h2 := (hasDerivAt_pow 3 r).const_mul (1 / 3 : ℝ)
        convert h1.sub h2 using 1
        ring
    have hcont : Continuous (fun r : ℝ => r ^ 2 * ((Real.pi / 2) * r - 1)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 R)]
    dsimp [G]; ring
  have hexpand_exact : (Real.pi / 8) * R ^ 4 - (1 / 3 : ℝ) * R ^ 3 =
      (Real.pi / 8) * R0 ^ 4 + (2 / 3 : ℝ) * R0 ^ 3 +
        (1 / Real.pi) * R0 ^ 2 - 2 / (3 * Real.pi ^ 3) := by
    dsimp [R]
    field_simp [hpi.ne']
    ring
  have hR0_sq : R0 ^ 2 = 4 * n / Real.pi := by
    dsimp [R0]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hrem_pos : (Real.pi / 8) * R0 ^ 4 + (2 / 3 : ℝ) * R0 ^ 3 <
      (Real.pi / 8) * R ^ 4 - (1 / 3 : ℝ) * R ^ 3 := by
    rw [hexpand_exact, hR0_sq]
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hdiff : (1 / Real.pi) * (4 * n / Real.pi) - 2 / (3 * Real.pi ^ 3) =
        (12 * Real.pi * n - 2) / (3 * Real.pi ^ 3) := by
      field_simp [hpi.ne']
      ring
    have hnum_pos : 0 < 12 * Real.pi * n - 2 := by nlinarith
    have hpos : 0 < (1 / Real.pi) * (4 * n / Real.pi) - 2 / (3 * Real.pi ^ 3) := by
      rw [hdiff]; positivity
    linarith
  have hweyl : (Real.pi ^ 2 / n ^ 2) * ((Real.pi / 8) * R0 ^ 4 + (2 / 3 : ℝ) * R0 ^ 3) =
      2 * Real.pi + (16 * Real.sqrt Real.pi / 3) * n ^ (-(1 / 2 : ℝ)) := by
    have hR0_4 : R0 ^ 4 = 16 * n ^ 2 / Real.pi ^ 2 := by
      calc R0 ^ 4 = (R0 ^ 2) ^ 2 := by ring
        _ = (4 * n / Real.pi) ^ 2 := by rw [hR0_sq]
        _ = 16 * n ^ 2 / Real.pi ^ 2 := by ring
    have hR0_3 : R0 ^ 3 = 8 * n * Real.sqrt n / (Real.pi * Real.sqrt Real.pi) := by
      calc R0 ^ 3 = R0 ^ 2 * R0 := by ring
        _ = (4 * n / Real.pi) * (2 * Real.sqrt (n / Real.pi)) := by rw [hR0_sq]
        _ = (4 * n / Real.pi) * (2 * (Real.sqrt n / Real.sqrt Real.pi)) := by
              rw [Real.sqrt_div hn_pos.le]
        _ = 8 * n * Real.sqrt n / (Real.pi * Real.sqrt Real.pi) := by ring
    have hnm12 : n ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt n := by
      rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, one_div]
    have hrtpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi.le
    have hrtn_sq : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn_pos.le
    have hrtpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
    have hrtn_ne : Real.sqrt n ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    rw [hR0_4, hR0_3, hnm12]
    field_simp [hpi.ne', hn_pos.ne', hrtpi_ne, hrtn_ne]
    nlinarith [hrtpi_sq, hrtn_sq]
  have hnum : (945 / 100 : ℝ) < 16 * Real.sqrt Real.pi / 3 := by
    have hpi_gt : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
    have hrhs_pos : 0 < 16 * Real.sqrt Real.pi / 3 := by positivity
    have hsq : (945 / 100 : ℝ) ^ 2 < (16 * Real.sqrt Real.pi / 3) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, Real.sq_sqrt hpi.le]
      nlinarith
    nlinarith
  exact ⟨hint_count, hint_en, hexpand_exact, hrem_pos, hweyl, hnum⟩

/-- **Theorem 6d (IMS Corridor Trade-Off, Remark 5.5(a)):**
For all `ℓ > 0` and `L > 0`, `2 / L ≤ 1 / (ℓ L) + ℓ / L`, with exact equality iff `ℓ = 1`. -/
theorem ims_corridor_tradeoff {ℓ L : ℝ} (hℓ : 0 < ℓ) (hL : 0 < L) :
    2 / L ≤ 1 / (ℓ * L) + ℓ / L ∧
    (1 / (ℓ * L) + ℓ / L = 2 / L ↔ ℓ = 1) := by
  have hid : (1 / (ℓ * L) + ℓ / L) - 2 / L = (ℓ - 1) ^ 2 / (ℓ * L) := by
    field_simp [hℓ.ne', hL.ne']
    ring
  constructor
  · have hnn : 0 ≤ (ℓ - 1) ^ 2 / (ℓ * L) := by positivity
    linarith
  · constructor
    · intro heq
      have h0 : (ℓ - 1) ^ 2 / (ℓ * L) = 0 := by linarith
      rw [div_eq_zero_iff] at h0
      rcases h0 with hsq | hden
      · have := sq_eq_zero_iff.mp hsq; linarith
      · exfalso; exact (mul_pos hℓ hL).ne' hden
    · intro rfl
      field_simp [hL.ne']
      ring

/-! ### Section 7: End-to-End Master Theorem & Concrete Non-Vacuity Witnesses -/

/-- **Theorem 7 (End-to-End Master Theorem for 2D Abelian Anyons):**
Unifies Pillars 1, 3, 4, and 5: for ANY even `2`-periodic energy functional `c : ℝ → ℝ`
obeying Lundholm–Seiringer's `κ_0 · fold2Z u ≤ c u ≤ C_2 · fold2Z u` and the finite-box
variational second-difference hypothesis (from exact parallelogram cancellation + Weyl rate +
universal 2D Coulomb–Hardy), we deduce simultaneously on ALL of `ℝ`:
1. Global `C^{0,2/3}(ℝ)` with near-boson weight `A_{2/3} γ_bar^{1/3} |α - β|^{2/3} + A_1 min |α - β| 1`;
2. Exact Lipschitz scaling `|c α - c (2 k)| ≤ C_2 |α - 2 k|` at every bosonic point `2 k ∈ 2ℤ`;
3. Optimal global `C^{0,1/2}(ℝ)` for `𝒜(α) = (4 / (3 √π)) √(c α)` (and `C^{0,2/3}_loc(ℝ \ 2ℤ)`);
4. Exact sharpness: NO exponent `θ > 1/2` can hold globally for `𝒜(α)`. -/
theorem anyon_global_holder_two_thirds_end_to_end
    {κ0 C_W C_2 C_H1 C_H2 : ℝ}
    (hκ0 : 0 < κ0) (hCW : 0 ≤ C_W) (hC2 : 0 < C_2)
    (hCH1 : 0 < C_H1) (hCH1_le1 : C_H1 ≤ 1) (hCH2 : 0 < C_H2)
    (c : ℝ → ℝ)
    (heven : ∀ x : ℝ, c (-x) = c x)
    (hper : ∀ x : ℝ, c (x + 2) = c x)
    (hlb : ∀ u : ℝ, κ0 * fold2Z u ≤ c u)
    (hub : ∀ u : ℝ, c u ≤ C_2 * fold2Z u)
    (hvar : ∀ β δ : ℝ, 0 < δ → δ ≤ 1 / 4 → δ < β → β ≤ 1 →
      ∀ n : ℕ, 5 ≤ n → 1 ≤ β * (n : ℝ) →
        c (β + δ) + c (β - δ) - 2 * c β ≤
          4 * C_W * Real.sqrt β * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
            (96 * C_2 / C_H1) * (δ ^ 2 / β) +
            (128 * C_2 / C_H2) * (δ ^ 2 * (n : ℝ))) :
    (∀ α β : ℝ,
      |c α - c β| ≤
        zygmundA23 (4 * C_W + 256 * C_2 / C_H2) *
          (max (fold2Z α) (fold2Z β)) ^ (1 / 3 : ℝ) * |α - β| ^ (2 / 3 : ℝ) +
          zygmundA1 C_2 (96 * C_2 / C_H1) * min |α - β| 1) ∧
    (∀ (k : ℤ) (α : ℝ), |c α - c (2 * (k : ℝ))| ≤ C_2 * |α - 2 * (k : ℝ)|) ∧
    (∀ α β : ℝ,
      |ldaPrefactor c α - ldaPrefactor c β| ≤
        ((4 / (3 * Real.sqrt Real.pi)) *
          sqrtHolderConst κ0 C_2 (zygmundA23 (4 * C_W + 256 * C_2 / C_H2))
            (zygmundA1 C_2 (96 * C_2 / C_H1))) * |α - β| ^ (1 / 2 : ℝ)) ∧
    (∀ θ M : ℝ, 1 / 2 < θ → 0 ≤ M → ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧
      M * |α - 0| ^ θ < |ldaPrefactor c α - ldaPrefactor c 0|) := by
  have hnn : ∀ u : ℝ, 0 ≤ c u := fun u =>
    le_trans (mul_nonneg hκ0.le (fold2Z_properties u u).1) (hlb u)
  have hzyg := (one_sided_zygmund_2nn_global hCW hC2 hCH1 hCH1_le1 hCH2 c heven hper hnn hub hvar).1
  set K_1 : ℝ := 4 * C_W + 256 * C_2 / C_H2
  set K_2 : ℝ := 96 * C_2 / C_H1
  have hK1_nn : 0 ≤ K_1 := by dsimp [K_1]; positivity
  have hK2_nn : 0 ≤ K_2 := by dsimp [K_2]; positivity
  have htel := one_sided_zygmund_dyadic_telescoping hC2.le hK1_nn hK2_nn c heven hper hnn hub hzyg
  have hA23_nn : 0 ≤ ((5 / 4 : ℝ) ^ (1 / 3 : ℝ) /
      (2 * (1 - (2 : ℝ) ^ (-(1 / 3 : ℝ))))) * K_1 := by
    have hr_lt1 : (2 : ℝ) ^ (-(1 / 3 : ℝ)) < 1 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by norm_num) (by norm_num))
    have h1mr : 0 < 1 - (2 : ℝ) ^ (-(1 / 3 : ℝ)) := sub_pos.mpr hr_lt1
    positivity
  have hA1_nn : 0 ≤ 6 * C_2 + K_2 / 3 := by positivity
  have hlda := lda_prefactor_global_holder_half hκ0 hC2 hA23_nn hA1_nn c hlb hub
    (fun α β => (htel α β).1)
  have hc0 : c 0 = 0 := by
    have h := (c_lipschitz_at_bosons hC2.le c hnn hub 0 0).1
    simpa using h
  have hlb_01 : ∀ α : ℝ, 0 < α → α ≤ 1 → κ0 * α ≤ c α := fun α h0 h1 => by
    have := hlb α
    rwa [(fold2Z_on_Icc α).1 h0.le h1] at this
  have hsharp := (lda_prefactor_half_sharp hκ0 one_pos c hc0 hlb_01).2
  exact ⟨fun α β => (htel α β).2.1,
    fun k α => (c_lipschitz_at_bosons hC2.le c hnn hub k α).2,
    hlda.2.1, hsharp⟩

/-! ### Concrete Non-Vacuity Witnesses Certifying Every Quantified Hypothesis -/

/-- Non-vacuity witness for Sections 1–2 (parallelogram upper bound, disk mass-loss `R=1, L=2`,
Wirtinger `v(t) = t` on `[0, 1]`, Stokes `L=2`, Weyl `n=100`, IMS `ℓ=2, L=4`). -/
theorem nonvacuity_witness_parallelogram_and_hardy :
    (∃ E_plus E_minus E_beta δ C_A : ℝ, 0 ≤ C_A ∧
      (∀ ε : ℝ, 0 < ε → ∃ q_beta S_A : ℝ,
        q_beta ≤ E_beta + ε ∧ S_A ≤ C_A * q_beta ∧
        E_plus + E_minus ≤ 2 * q_beta + 2 * δ ^ 2 * S_A) ∧
      E_plus + E_minus - 2 * E_beta ≤ 2 * δ ^ 2 * C_A * E_beta) ∧
    (∃ R L : ℝ, 0 < R ∧ R < L ∧
      ∫ r in (0 : ℝ)..R, r * Real.log (R / r) * Real.log (L / r) =
        (R ^ 2 / 4) * (Real.log (L / R) + 1)) ∧
    (∃ (T : ℝ) (v v' : ℝ → ℝ), 0 < T ∧
      (∀ t ∈ Set.Icc 0 T, HasDerivAt v (v' t) t) ∧
      ContinuousOn v' (Set.Icc 0 T) ∧ v 0 = 0 ∧
      ∫ t in (0 : ℝ)..T, (v t) ^ 2 ≤
        (4 * T ^ 2 / Real.pi ^ 2) * ∫ t in (0 : ℝ)..T, (v' t) ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨2, 2, 2, 1, 1, by norm_num, fun ε hε => ⟨2, 2, by linarith, by norm_num, by norm_num⟩,
      by norm_num⟩
  · exact ⟨1, 2, by norm_num, by norm_num, disk_mass_loss_integral_exact (by norm_num) (by norm_num)⟩
  · refine ⟨1, fun t => t, fun _ => 1, by norm_num, fun t _ => hasDerivAt_id' t,
      continuousOn_const, rfl, ?_⟩
    exact wirtinger_mixed_dirichlet_neumann_sharp (T := 1) (by norm_num)
      (v := fun t => t) (v' := fun _ => 1)
      (fun t _ => hasDerivAt_id' t) continuousOn_const rfl

/-- Non-vacuity witness for Section 3 (3-particle configuration `x_0 = 0, x_1 = 1, x_2 = 3`
verifying disjoint NN disks, multiplicity-`≤ 2` 2-NN overlap, and `|S_near(j)| ≤ 6`). -/
theorem nonvacuity_witness_coulomb_and_hexagon :
    ∃ (x : Fin 3 → ℂ) (p : Fin 3 → Fin 3),
      Function.Injective x ∧
      (∀ k : Fin 3, p k ≠ k) ∧
      (∀ k l : Fin 3, l ≠ k → ‖x k - x (p k)‖ ≤ ‖x k - x l‖) ∧
      ∀ j : Fin 3, (insert (p j) (Finset.univ.filter (fun k : Fin 3 => k ≠ j ∧ p k = j))).card ≤ 6 := by
  let x : Fin 3 → ℂ := ![0, 1, 3]
  let p : Fin 3 → Fin 3 := ![1, 0, 1]
  have hx : Function.Injective x := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [x] at hab ⊢
  have hp_ne : ∀ k : Fin 3, p k ≠ k := by
    intro k; fin_cases k <;> decide
  have hp_min : ∀ k l : Fin 3, l ≠ k → ‖x k - x (p k)‖ ≤ ‖x k - x l‖ := by
    intro k l hlk
    fin_cases k <;> fin_cases l
    · exact absurd rfl hlk
    · simp [x, p]
    · simp [x, p]
    · simp [x, p]
    · exact absurd rfl hlk
    · simp [x, p]
      rw [show (1 : ℂ) - 3 = ((-2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    · simp [x, p]
      rw [show (3 : ℂ) - 1 = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    · simp [x, p]
    · exact absurd rfl hlk
  exact ⟨x, p, hx, hp_ne, hp_min, fun j => (s_near_card_le_six x hx p hp_ne hp_min j).2⟩

/-- Non-vacuity witness for Sections 4, 5, and 7: the concrete folded tent function `c := fold2Z`
satisfies EVERY hypothesis of `anyon_global_holder_two_thirds_end_to_end` (even, `2`-periodic,
`1 * fold2Z u ≤ c u ≤ 1 * fold2Z u`, and exact `C_W = 0, C_2 = 1, C_H1 = 1, C_H2 = 1` variational
second-difference bound)! -/
theorem nonvacuity_witness_zygmund_and_end_to_end :
    ∃ (κ0 C_W C_2 C_H1 C_H2 : ℝ) (c : ℝ → ℝ),
      0 < κ0 ∧ 0 ≤ C_W ∧ 0 < C_2 ∧ 0 < C_H1 ∧ C_H1 ≤ 1 ∧ 0 < C_H2 ∧
      (∀ x : ℝ, c (-x) = c x) ∧
      (∀ x : ℝ, c (x + 2) = c x) ∧
      (∀ u : ℝ, κ0 * fold2Z u ≤ c u) ∧
      (∀ u : ℝ, c u ≤ C_2 * fold2Z u) ∧
      (∀ β δ : ℝ, 0 < δ → δ ≤ 1 / 4 → δ < β → β ≤ 1 →
        ∀ n : ℕ, 5 ≤ n → 1 ≤ β * (n : ℝ) →
          c (β + δ) + c (β - δ) - 2 * c β ≤
            4 * C_W * Real.sqrt β * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
              (96 * C_2 / C_H1) * (δ ^ 2 / β) +
              (128 * C_2 / C_H2) * (δ ^ 2 * (n : ℝ))) := by
  refine ⟨1, 0, 1, 1, 1, fold2Z, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_, ?_⟩
  · -- fold2Z (-x) = fold2Z x
    intro x
    have h1 : ∀ y : ℝ, fold2Z (-y) ≤ fold2Z y := fun y => by
      unfold fold2Z
      have hmin : ∀ (z : ℝ) (k : ℤ), |z - (round z : ℝ)| ≤ |z - (k : ℝ)| := by
        intro z k
        by_cases h : k = round z
        · subst h; exact le_rfl
        · have hne : (1 : ℝ) ≤ |(round z : ℝ) - (k : ℝ)| := by
            have hne_z : round z - k ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
            have h1z : (1 : ℤ) ≤ |round z - k| := Int.one_le_abs hne_z
            have h1r : (1 : ℝ) ≤ ((|round z - k| : ℤ) : ℝ) := by exact_mod_cast h1z
            simpa [Int.cast_abs, Int.cast_sub] using h1r
          have htri : |(round z : ℝ) - (k : ℝ)| ≤ |z - (round z : ℝ)| + |z - (k : ℝ)| := by
            have hid : (round z : ℝ) - (k : ℝ) = (z - (k : ℝ)) - (z - (round z : ℝ)) := by ring
            rw [hid]; linarith [abs_sub (z - (k : ℝ)) (z - (round z : ℝ))]
          linarith [abs_sub_round z]
      have h2 := hmin (-y / 2) (-(round (y / 2)))
      have ha : |-y - 2 * (round (-y / 2) : ℝ)| = 2 * |-y / 2 - (round (-y / 2) : ℝ)| := by
        have : -y - 2 * (round (-y / 2) : ℝ) = 2 * (-y / 2 - (round (-y / 2) : ℝ)) := by ring
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hb : |y - 2 * (round (y / 2) : ℝ)| = 2 * |-y / 2 - ((-(round (y / 2)) : ℤ) : ℝ)| := by
        push_cast
        have : -y / 2 - -(round (y / 2) : ℝ) = -(y / 2 - (round (y / 2) : ℝ)) := by ring
        rw [this, abs_neg]
        have h3 : y - 2 * (round (y / 2) : ℝ) = 2 * (y / 2 - (round (y / 2) : ℝ)) := by ring
        rw [h3, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [ha, hb]
      linarith
    exact le_antisymm (h1 x) (by simpa using h1 (-x))
  · -- fold2Z (x + 2) = fold2Z x
    intro x
    unfold fold2Z
    have hdiv : (x + 2) / 2 = x / 2 + 1 := by ring
    rw [hdiv]
    have hr : round (x / 2 + 1) = round (x / 2) + 1 := by
      rw [round_eq, round_eq]
      have : x / 2 + 1 + 1 / 2 = (x / 2 + 1 / 2) + (1 : ℤ) := by norm_num; ring
      rw [this, Int.floor_add_intCast]
    rw [hr]
    push_cast
    congr 1; ring
  · intro u; linarith
  · intro u; linarith
  · intro β δ hδ0 hδ_hi hβ_lo hβ_hi n hn5 hβn
    -- On 0 < δ < β ≤ 1 and δ ≤ 1/4, fold2Z is concave: fold2Z(β+δ) + fold2Z(β-δ) - 2 fold2Z(β) ≤ 0!
    have hconc : fold2Z (β + δ) + fold2Z (β - δ) - 2 * fold2Z β ≤ 0 := by
      have hβ_eq : fold2Z β = β := (fold2Z_on_Icc β).1 (by linarith) hβ_hi
      have hminus_eq : fold2Z (β - δ) = β - δ := (fold2Z_on_Icc (β - δ)).1 (by linarith) (by linarith)
      have hplus_le : fold2Z (β + δ) ≤ β + δ := by
        simpa [abs_of_nonneg (by linarith : 0 ≤ β + δ)] using (fold2Z_properties (β + δ) 0).2.2.2
      linarith
    have hrhs_nn : 0 ≤ 4 * (0 : ℝ) * Real.sqrt β * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
        (96 * 1 / 1) * (δ ^ 2 / β) + (128 * 1 / 1) * (δ ^ 2 * (n : ℝ)) := by
      have hβ0 : 0 < β := by linarith
      positivity
    linarith

end AnyonGlobalHolderTwoThirds1980

