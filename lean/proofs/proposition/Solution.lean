import Target

-- The product bound adapts Lean code by The Omega Institute, copyright 2026.
-- Source D5/S3/Quantum/Information/CoherenceVectorSpectrumProductBound.lean
-- Trureturing revision 7cfd2ed6a4642d3600ad3cde8fd21ebb5b34e948.
-- Apache License 2.0, reproduced in the repository LICENSE.
-- Adapted to the frozen target and Mathlib spectral lemmas.

open AlvarezTensorBound
open scoped BigOperators ComplexOrder MatrixOrder
open Matrix

private noncomputable def largestEigenvalue {d : ℕ}
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.IsHermitian) : ℝ :=
  sSup (Set.range hρ.eigenvalues)

private lemma column_ensemble {d : ℕ} (hd : 1 ≤ d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef ∧ ρ.trace = 1) :
    ∃ (p : Fin d → ℝ) (ψ : Fin d → Fin d → ℂ),
      IsDecomposition ρ d p ψ ∧
      (∀ j, p j = (ρ j j).re) ∧
      ∀ i j, p j * Complex.normSq (ψ j i) = Complex.normSq (CFC.sqrt ρ i j) := by
  classical
  let a := CFC.sqrt ρ
  let p : Fin d → ℝ := fun j => (ρ j j).re
  let ψ : Fin d → Fin d → ℂ := fun j i =>
    if p j = 0 then (Pi.single (⟨0, hd⟩ : Fin d) (1 : ℂ) : Fin d → ℂ) i
    else a i j / (Real.sqrt (p j) : ℂ)
  have ha : a.IsHermitian := (CFC.sqrt_nonneg ρ).posSemidef.isHermitian
  have haa : a * a = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.1.nonneg
  have hp (j : Fin d) : 0 ≤ p j := (Complex.nonneg_iff.mp hρ.1.diag_nonneg).1
  have hnorm (j : Fin d) : (∑ i, Complex.normSq (a i j)) = p j := by
    have h : aᴴ * a = ρ := by rw [ha.eq, haa]
    have he := congrArg (fun b : Matrix (Fin d) (Fin d) ℂ => (b j j).re) h
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] using he
  have hzero (j : Fin d) (hz : p j = 0) (i : Fin d) : a i j = 0 := by
    have hs : (∑ i, Complex.normSq (a i j)) = 0 := (hnorm j).trans hz
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => Complex.normSq_nonneg (a i j))).mp hs
      i (Finset.mem_univ i)
    exact Complex.normSq_eq_zero.mp hi
  have hcol (i j : Fin d) : p j * Complex.normSq (ψ j i) = Complex.normSq (a i j) := by
    by_cases hz : p j = 0
    · rw [hz, zero_mul, hzero j hz i, Complex.normSq_zero]
    · have hsq : Real.sqrt (p j) * Real.sqrt (p j) = p j := Real.mul_self_sqrt (hp j)
      change p j * Complex.normSq (if p j = 0 then _ else _) = _
      rw [ite_eq_right hz, Complex.normSq_div, Complex.normSq_ofReal, hsq,
        mul_div_cancel₀ _ hz]
  have hunit (j : Fin d) : (∑ i, Complex.normSq (ψ j i)) = 1 := by
    by_cases hz : p j = 0
    · change (∑ i, Complex.normSq (if p j = 0 then _ else _)) = 1
      simp only [hz, ite_true, Pi.single_apply, apply_ite, Complex.normSq_one,
        Complex.normSq_zero]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    · have hs := Finset.sum_congr rfl (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) =>
        hcol i j)
      rw [← Finset.mul_sum, hnorm j] at hs
      exact (mul_left_cancel₀ hz (hs.trans (mul_one (p j)).symm))
  have houter (j : Fin d) (i k : Fin d) :
      (p j : ℂ) * (ψ j i * star (ψ j k)) = a i j * star (a k j) := by
    by_cases hz : p j = 0
    · rw [hz, Complex.ofReal_zero, zero_mul, hzero j hz i, zero_mul]
    · have hsq : (Real.sqrt (p j) : ℂ) * (Real.sqrt (p j) : ℂ) = (p j : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt (hp j)
      change (p j : ℂ) * ((if p j = 0 then _ else _) * star (if p j = 0 then _ else _)) = _
      rw [ite_eq_right hz, ite_eq_right hz, star_div₀, Complex.star_def, Complex.conj_ofReal,
        div_mul_div_comm, hsq, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz)]
  refine ⟨p, ψ, ⟨hp, ?_, hunit, ?_⟩, fun _ => rfl, hcol⟩
  · have ht := congrArg Complex.re hρ.2
    change (∑ j, ρ j j).re = (1 : ℂ).re at ht
    simpa only [Complex.re_sum, Complex.one_re] using ht
  · calc
      ρ = a * aᴴ := by rw [ha.eq, haa]
      _ = ∑ j, (p j : ℂ) • Matrix.vecMulVec (ψ j) (star (ψ j)) := by
        ext i k
        rw [Matrix.mul_apply, Matrix.sum_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.vecMulVec_apply, Pi.star_apply]
        exact (houter j i k).symm

private lemma rearrangement_max {d : ℕ} (hd : 1 ≤ d) (x : Fin d → ℝ) (i : Fin d) :
    x i ≤ decreasingRearrangement x ⟨0, hd⟩ := by
  rw [decreasingRearrangement]
  have h := Tuple.monotone_sort (α := ℝᵒᵈ) x
    (show (⟨0, hd⟩ : Fin d) ≤ (Tuple.sort (α := ℝᵒᵈ) x).symm i from Nat.zero_le _)
  change x (Tuple.sort (α := ℝᵒᵈ) x ((Tuple.sort (α := ℝᵒᵈ) x).symm i)) ≤ _ at h
  rwa [Equiv.apply_symm_apply] at h

private lemma first_component_bound {d : ℕ} (hd : 1 ≤ d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (ν : Fin d → ℝ)
    (hν : IsMajorizationUpperBound ρ ν)
    (p : Fin d → ℝ) (ψ : Fin d → Fin d → ℂ)
    (hdec : IsDecomposition ρ d p ψ)
    (hcol : ∀ i j, p j * Complex.normSq (ψ j i) = Complex.normSq (CFC.sqrt ρ i j)) :
    (∑ j, (CFC.sqrt ρ j j).re ^ 2) ≤ ν ⟨0, hd⟩ := by
  classical
  let u : Fin d → ℝ := fun i => ∑ j, p j * decreasingRearrangement ((fun k => Complex.normSq (ψ j k))) i
  have hu : u ∈ coherenceSet ρ := by
    rw [coherenceSet]
    exact ⟨d, p, ψ, hdec, rfl⟩
  rw [IsMajorizationUpperBound] at hν
  have htake (x : Fin d → ℝ) : ((List.ofFn x).take 1).sum = x ⟨0, hd⟩ := by
    cases d with
    | zero => exact (Nat.not_succ_le_zero 0 hd).elim
    | succ n =>
      simp only [List.ofFn_succ, List.take_succ_cons, List.take_zero,
        List.sum_cons, List.sum_nil, add_zero]
      rfl
  have hmaj := hν.2 u hu
  have hfirst := hmaj.1 1 (le_refl _) (by simpa only [List.length_ofFn] using hd)
  rw [htake, htake] at hfirst
  calc
    (∑ j, (CFC.sqrt ρ j j).re ^ 2) ≤ ∑ j, Complex.normSq (CFC.sqrt ρ j j) := by
      apply Finset.sum_le_sum
      intro j _
      simpa only [pow_two] using Complex.re_sq_le_normSq (CFC.sqrt ρ j j)
    _ = ∑ j, p j * Complex.normSq (ψ j j) :=
      Finset.sum_congr rfl (fun j _ => (hcol j j).symm)
    _ ≤ u ⟨0, hd⟩ := by
      apply Finset.sum_le_sum
      intro j _
      exact mul_le_mul_of_nonneg_left (rearrangement_max hd ((fun k => Complex.normSq (ψ j k))) j)
        (hdec.1 j)
    _ ≤ decreasingRearrangement u ⟨0, hd⟩ := rearrangement_max hd u ⟨0, hd⟩
    _ ≤ ν ⟨0, hd⟩ := hfirst

private lemma diagonal_cauchy_schwarz {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) :
    (CFC.sqrt ρ).trace.re ^ 2 ≤ (d : ℝ) * ∑ j, (CFC.sqrt ρ j j).re ^ 2 := by
  simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Finset.card_univ,
    Fintype.card_fin] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j : Fin d => (CFC.sqrt ρ j j).re))

private lemma trace_cfc_diagonal_sum {d : ℕ} (a : Matrix (Fin d) (Fin d) ℂ)
    (ha : a.IsHermitian) (f : ℝ → ℝ) :
    (cfc f a).trace.re = ∑ i, f (ha.eigenvalues i) := by
  rw [ha.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  rw [Matrix.trace_mul_cycle]
  simp

private lemma trace_sqrt_spectral {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.PosSemidef ∧ ρ.trace = 1) :
    (CFC.sqrt ρ).trace.re = ∑ i, Real.sqrt (hρ.1.isHermitian.eigenvalues i) := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ ρ hρ.1.nonneg,
    trace_cfc_diagonal_sum ρ hρ.1.isHermitian]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Real.coe_sqrt, Real.coe_toNNReal _ (hρ.1.eigenvalues_nonneg i)]

private lemma spectral_bound {d : ℕ} (hd : 1 ≤ d)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef ∧ ρ.trace = 1) :
    0 < largestEigenvalue hρ.1.isHermitian ∧ 1 / Real.sqrt (largestEigenvalue hρ.1.isHermitian) ≤ (CFC.sqrt ρ).trace.re := by
  classical
  have hsum : (∑ i, hρ.1.isHermitian.eigenvalues i) = 1 := by
    have h := hρ.1.isHermitian.trace_eq_sum_eigenvalues.symm.trans hρ.2
    simpa using congrArg Complex.re h
  have hle (i : Fin d) : hρ.1.isHermitian.eigenvalues i ≤ largestEigenvalue hρ.1.isHermitian := by
    rw [largestEigenvalue]
    exact le_csSup (Set.finite_range _).bddAbove ⟨i, rfl⟩
  have hl : 0 < largestEigenvalue hρ.1.isHermitian := by
    by_contra hn
    have hlzero : largestEigenvalue hρ.1.isHermitian = 0 :=
      le_antisymm (le_of_not_gt hn)
        ((hρ.1.eigenvalues_nonneg ⟨0, hd⟩).trans (hle ⟨0, hd⟩))
    have hzero : ∀ i, hρ.1.isHermitian.eigenvalues i = 0 := by
      intro i
      exact le_antisymm ((hle i).trans hlzero.le) (hρ.1.eigenvalues_nonneg i)
    simp only [hzero, Finset.sum_const_zero] at hsum
    norm_num at hsum
  refine ⟨hl, ?_⟩
  rw [trace_sqrt_spectral ρ hρ]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hl)).mpr
  calc
    1 = ∑ i, hρ.1.isHermitian.eigenvalues i := hsum.symm
    _ ≤ ∑ i, Real.sqrt (hρ.1.isHermitian.eigenvalues i) *
        Real.sqrt (largestEigenvalue hρ.1.isHermitian) := by
      apply Finset.sum_le_sum
      intro i _
      calc
        _ = Real.sqrt (hρ.1.isHermitian.eigenvalues i) *
            Real.sqrt (hρ.1.isHermitian.eigenvalues i) :=
          (Real.mul_self_sqrt (hρ.1.eigenvalues_nonneg i)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hle i)) (Real.sqrt_nonneg _)
    _ = _ := (Finset.sum_mul _ _ _).symm

private lemma assemble_bound (d : ℕ) (hd : 1 ≤ d) (v l t s : ℝ)
    (hl : 0 < l) (ht : 1 / Real.sqrt l ≤ t)
    (hcs : t ^ 2 ≤ (d : ℝ) * s) (hv : s ≤ v) : 1 / (d : ℝ) ≤ v * l := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d from hd)
  have hsqrt : 0 < Real.sqrt l := Real.sqrt_pos.mpr hl
  have htpos : 0 ≤ t := (le_of_lt (one_div_pos.mpr hsqrt)).trans ht
  have hsq : (1 / Real.sqrt l) ^ 2 ≤ t ^ 2 := sq_le_sq₀ (by positivity) htpos |>.mpr ht
  have hmul : 1 ≤ l * t ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hsq hl.le
    have heq : l * (1 / Real.sqrt l) ^ 2 = 1 := by
      rw [div_pow, one_pow, Real.sq_sqrt hl.le, mul_one_div_cancel hl.ne']
    rwa [heq] at h
  apply (div_le_iff₀ hdpos).mpr
  calc
    1 ≤ l * t ^ 2 := hmul
    _ ≤ l * ((d : ℝ) * s) := mul_le_mul_of_nonneg_left hcs hl.le
    _ ≤ l * ((d : ℝ) * v) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hdpos.le) hl.le
    _ = v * l * (d : ℝ) := by ring

theorem coherenceSpectrumProductBound (d : ℕ) (hd : 1 ≤ d) (ρ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.PosSemidef ∧ ρ.trace = 1) (ν : Fin d → ℝ) (hν : IsMajorizationUpperBound ρ ν) :
    1 / (d : ℝ) ≤ ν ⟨0, hd⟩ * largestEigenvalue hρ.1.isHermitian := by
  obtain ⟨p, ψ, hdec, _, hcol⟩ := column_ensemble hd ρ hρ
  obtain ⟨hl, ht⟩ := spectral_bound hd ρ hρ
  exact assemble_bound d hd _ _ _ _ hl ht (diagonal_cauchy_schwarz ρ)
    (first_component_bound hd ρ ν hν p ψ hdec hcol)



private noncomputable def flatTail {n : ℕ} (head tail : ℝ) (i : Fin n) : ℝ :=
  if i.val = 0 then head else tail

private theorem flatTail_majorized {n : ℕ} (nPos : 0 < n)
    (x : Fin n → ℝ) (head tail : ℝ) (hx : Antitone x)
    (headBound : head ≤ x ⟨0,nPos⟩)
    (hSum : (∑ i, x i) = ∑ i : Fin n, flatTail head tail i) :
    Majorizes x (flatTail head tail) := by
  constructor
  · intro k hk _
    rw [List.sum_take_ofFn, List.sum_take_ofFn]
    by_cases prefixBound : ∀ (i : Fin n), i.val < k → flatTail head tail i ≤ x i
    · exact Finset.sum_le_sum (fun i hi => prefixBound i (Finset.mem_filter.mp hi).2)
    · push Not at prefixBound
      obtain ⟨index, hi, hSmall⟩ := prefixBound
      have hne : index.val ≠ 0 := by
        intro hzero
        have he : index = ⟨0,nPos⟩ := Fin.ext hzero
        subst index
        exact not_lt_of_ge (by simpa [flatTail] using headBound) hSmall
      have htail : x index < tail := by simpa [flatTail, hne] using hSmall
      have hOther : (∑ j with ¬ j.val < k, x j) ≤
          ∑ j : Fin n with ¬ j.val < k, flatTail head tail j := by
        apply Finset.sum_le_sum
        intro j hj
        have hjk : k ≤ j.val := Nat.le_of_not_gt (Finset.mem_filter.mp hj).2
        have hjpos : j.val ≠ 0 := by omega
        have hidx : index ≤ j := Nat.le_of_lt (hi.trans_le hjk)
        simpa [flatTail, hjpos] using (hx hidx).trans htail.le
      have hsplitX := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin n)) (fun i => i.val < k) x
      have hsplitY := Finset.sum_filter_add_sum_filter_not
        (Finset.univ : Finset (Fin n)) (fun i => i.val < k) (flatTail head tail)
      linarith [hsplitX, hsplitY, hOther]
  · simpa only [List.sum_ofFn] using hSum

private theorem flatTail_sum {n : ℕ} (hn : n ≠ 0) (head tail : ℝ) :
    (∑ i : Fin n, flatTail head tail i) = head + ((n : ℝ) - 1) * tail := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [Fin.sum_univ_succ]
    simp [flatTail, Nat.cast_succ]


private theorem rearrangement_antitone {n : ℕ} (x : Fin n → ℝ) :
    Antitone (decreasingRearrangement x) := by
  intro a b hab
  exact Tuple.monotone_sort (α := ℝᵒᵈ) x hab

private theorem rearrangement_sum {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, decreasingRearrangement x i) = ∑ i, x i := by
  exact Equiv.sum_comp (Tuple.sort (α := ℝᵒᵈ) x) x

theorem wishpool_solution : wishpool_target_prop := by
  intro d hd
  let n := d*d
  have hd0 : 0 < d := by omega
  have hn : 1 < n := by
    dsimp [n]
    nlinarith
  have hdR : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hnR : (1 : ℝ) < n := by exact_mod_cast hn
  let head : ℝ := 1 / d
  let tail : ℝ := (1-head)/((n : ℝ)-1)
  let b : Fin n → ℝ := flatTail head tail
  let first : Fin n := ⟨0, by omega⟩
  have headpos : 0 < head := by dsimp [head]; positivity
  have headle : head ≤ 1 := by dsimp [head]; exact (div_le_iff₀ (by linarith)).mpr (by linarith)
  have tailpos : 0 ≤ tail := by dsimp [tail]; exact div_nonneg (by linarith) (by linarith)
  have head_gt_uniform : 1 / (n : ℝ) < head := by
    dsimp [head, n]
    push_cast
    apply div_lt_div_of_pos_left zero_lt_one (by linarith)
    nlinarith [mul_pos (show (0:ℝ) < d by linarith) (show (0:ℝ) < d-1 by linarith)]
  have taille : tail ≤ head := by
    dsimp [tail]
    apply (div_le_iff₀ (by linarith)).mpr
    have h := (div_lt_iff₀ (show 0 < (n : ℝ) by linarith)).mp head_gt_uniform
    linarith
  have hb_first : b first = head := by simp [b, flatTail, first]
  have hb_sum : (∑ i, b i) = 1 := by
    rw [show b = flatTail head tail from rfl, flatTail_sum (by omega)]
    dsimp [tail]
    rw [mul_div_cancel₀ _ (by linarith : (n : ℝ) - 1 ≠ 0)]
    ring
  have hb_sort : Antitone b := by
    intro i j hij
    by_cases hj : j.val = 0
    · have he : i.val = 0 := by have h : i.val ≤ j.val := hij; omega
      simp [b, flatTail, hj, he]
    · by_cases hi : i.val = 0
      · simpa [b, flatTail, hj, hi] using taille
      · simp [b, flatTail, hj, hi]
  have hUniformSum : (∑ i : Fin n, uniform n i) = 1 := by
    simp [uniform, show (n : ℝ) ≠ 0 by linarith]
  refine ⟨b, ⟨hb_sort, ?_, hb_sum⟩, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val = 0
    · simpa [b, flatTail, hi] using headpos.le
    · simpa [b, flatTail, hi] using tailpos
  · have hflat : flatTail (1/(n : ℝ)) (1/(n : ℝ)) = (uniform n : Fin n → ℝ) := by
      ext i
      simp [flatTail, uniform]
    rw [← hflat]
    apply flatTail_majorized (by omega) b _ _ hb_sort
    · exact head_gt_uniform.le.trans_eq hb_first.symm
    · rw [hflat, hb_sum, hUniformSum]
  · intro he
    have h := congrFun he first
    rw [hb_first] at h
    exact (ne_of_gt head_gt_uniform) h
  · intro ρ hρ traceOne ν coh
    let spec := sortedSpectrum hρ.isHermitian
    let ij := (finProdFinEquiv : Fin d × Fin d ≃ Fin (d*d))
    let products : Fin (d*d) → ℝ := fun i =>
      ν (ij.symm i).1 * spec (ij.symm i).2
    have specSum : (∑ i, spec i) = 1 := by
      change (∑ i, decreasingRearrangement _ i) = 1
      rw [rearrangement_sum]
      have h := hρ.isHermitian.trace_eq_sum_eigenvalues.symm.trans traceOne
      simpa using congrArg Complex.re h
    have tensorSum : (∑ i, decreasingRearrangement products i) = 1 := by
      rw [rearrangement_sum]
      calc
        (∑ i, products i) = ∑ pair : Fin d × Fin d, ν pair.1 * spec pair.2 :=
          Equiv.sum_comp ij.symm (fun pair : Fin d × Fin d => ν pair.1 * spec pair.2)
        _ = 1 := by
          rw [Fintype.sum_prod_type]
          simp [← Finset.mul_sum, specSum, coh.1.1.2.2]
    have hEigen : largestEigenvalue hρ.isHermitian ≤ spec ⟨0, hd0⟩ := by
      unfold largestEigenvalue
      have : Nonempty (Fin d) := ⟨⟨0,hd0⟩⟩
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨i, rfl⟩
      exact rearrangement_max hd0 _ i
    have hProduct : head ≤ products (ij (⟨0, hd0⟩, ⟨0, hd0⟩)) := by
      calc
        head ≤ ν ⟨0,hd0⟩ * largestEigenvalue hρ.isHermitian :=
          coherenceSpectrumProductBound d hd0 ρ ⟨hρ, traceOne⟩ ν coh.1
        _ ≤ ν ⟨0,hd0⟩ * spec ⟨0,hd0⟩ :=
          mul_le_mul_of_nonneg_left hEigen (coh.1.1.2.1 _)
        _ = _ := by simp [products]
    change Majorizes (decreasingRearrangement products) b
    apply flatTail_majorized (by omega) _ _ _ (rearrangement_antitone products)
    · exact hProduct.trans (rearrangement_max (by omega) products _)
    · rw [tensorSum]
      exact hb_sum.symm
