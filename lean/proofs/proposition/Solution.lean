import Target

private lemma isHermitian_of_positive {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i j, A i j = star (A j i)) : A.IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, (hA i j).symm]

private lemma re_trace_mul_nonneg {d : ℕ} {A C : Matrix (Fin d) (Fin d) ℂ}
    (hA1 : ∀ i j, A i j = star (A j i))
    (hA2 : ∀ v : Fin d → ℂ,
      0 ≤ Complex.re (Finset.sum Finset.univ (fun i =>
        star (v i) * Finset.sum Finset.univ (fun j => A i j * v j))))
    (hC2 : ∀ v : Fin d → ℂ,
      0 ≤ Complex.re (Finset.sum Finset.univ (fun i =>
        star (v i) * Finset.sum Finset.univ (fun j => C i j * v j)))) :
    0 ≤ Complex.re (Matrix.trace (A * C)) := by
  have hAh : A.IsHermitian := isHermitian_of_positive hA1
  let U : Matrix (Fin d) (Fin d) ℂ := (hAh.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let D : Matrix (Fin d) (Fin d) ℂ := Matrix.diagonal (Complex.ofReal ∘ hAh.eigenvalues)
  have hspec : A = U * D * U.conjTranspose := by
    have h1 := hAh.spectral_theorem
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using h1
  have hU_left : U.conjTranspose * U = 1 := by
    have h1 := (Unitary.mem_iff.mp hAh.eigenvectorUnitary.property).1
    simpa [U, Matrix.star_eq_conjTranspose] using h1
  have hdiagA : U.conjTranspose * A * U = D := by
    calc U.conjTranspose * A * U
        = U.conjTranspose * (U * D * U.conjTranspose) * U := by rw [hspec]
      _ = (U.conjTranspose * U) * D * (U.conjTranspose * U) := by simp [Matrix.mul_assoc]
      _ = D := by rw [hU_left, Matrix.one_mul, Matrix.mul_one]
  have heig_nonneg : ∀ k : Fin d, 0 ≤ hAh.eigenvalues k := by
    intro k
    have hk : ((hAh.eigenvalues k : ℝ) : ℂ) = (U.conjTranspose * A * U) k k := by
      rw [hdiagA]
      simp [D]
    have hval : (U.conjTranspose * A * U) k k =
        Finset.sum Finset.univ (fun i =>
          star (U i k) * Finset.sum Finset.univ (fun j => A i j * U j k)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    have hre : hAh.eigenvalues k = Complex.re ((U.conjTranspose * A * U) k k) := by
      rw [← hk]
      simp
    rw [hre, hval]
    exact hA2 (fun i => U i k)
  have htr : Matrix.trace (A * C) = Matrix.trace (D * (U.conjTranspose * C * U)) := by
    calc Matrix.trace (A * C)
        = Matrix.trace ((U * D * U.conjTranspose) * C) := by rw [hspec]
      _ = Matrix.trace (U * (D * (U.conjTranspose * C))) := by simp [Matrix.mul_assoc]
      _ = Matrix.trace ((D * (U.conjTranspose * C)) * U) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace (D * (U.conjTranspose * C * U)) := by simp [Matrix.mul_assoc]
  rw [htr]
  have htr_sum : Matrix.trace (D * (U.conjTranspose * C * U)) =
      Finset.sum Finset.univ (fun k : Fin d =>
        ((hAh.eigenvalues k : ℝ) : ℂ) * (U.conjTranspose * C * U) k k) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, D, Matrix.diagonal]
  rw [htr_sum, Complex.re_sum]
  refine Finset.sum_nonneg (fun k _ => ?_)
  have hmul : Complex.re (((hAh.eigenvalues k : ℝ) : ℂ) * (U.conjTranspose * C * U) k k) =
      hAh.eigenvalues k * Complex.re ((U.conjTranspose * C * U) k k) := by
    simp
  rw [hmul]
  refine mul_nonneg (heig_nonneg k) ?_
  have hval : (U.conjTranspose * C * U) k k =
      Finset.sum Finset.univ (fun i =>
        star (U i k) * Finset.sum Finset.univ (fun j => C i j * U j k)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    refine Finset.sum_congr rfl (fun j _ => ?_)
    ring
  rw [hval]
  exact hC2 (fun i => U i k)

private lemma re_trace_mul_le_one {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    {E : ZMod 3 → Matrix (Fin d) (Fin d) ℂ} (b : ZMod 3)
    (hρ1 : ∀ i j, ρ i j = star (ρ j i))
    (hρ2 : ∀ v : Fin d → ℂ,
      0 ≤ Complex.re (Finset.sum Finset.univ (fun i =>
        star (v i) * Finset.sum Finset.univ (fun j => ρ i j * v j))))
    (hρtr : Matrix.trace ρ = 1)
    (hEpos : ∀ c : ZMod 3, ∀ v : Fin d → ℂ,
      0 ≤ Complex.re (Finset.sum Finset.univ (fun i =>
        star (v i) * Finset.sum Finset.univ (fun j => E c i j * v j))))
    (hEsum : Finset.sum Finset.univ E = (1 : Matrix (Fin d) (Fin d) ℂ)) :
    Complex.re (Matrix.trace (ρ * E b)) ≤ 1 := by
  let C : Matrix (Fin d) (Fin d) ℂ := (1 : Matrix (Fin d) (Fin d) ℂ) - E b
  have hC_eq : C = Finset.sum (Finset.univ.erase b) E := by
    have h1 := Finset.add_sum_erase Finset.univ E (Finset.mem_univ b)
    rw [hEsum] at h1
    dsimp [C]
    exact (eq_sub_of_add_eq' h1).symm
  have hC2 : ∀ v : Fin d → ℂ,
      0 ≤ Complex.re (Finset.sum Finset.univ (fun i =>
        star (v i) * Finset.sum Finset.univ (fun j => C i j * v j))) := by
    intro v
    have hsum : Finset.sum Finset.univ (fun i =>
        star (v i) * Finset.sum Finset.univ (fun j => C i j * v j)) =
      Finset.sum (Finset.univ.erase b) (fun c =>
        Finset.sum Finset.univ (fun i =>
          star (v i) * Finset.sum Finset.univ (fun j => E c i j * v j))) := by
      calc Finset.sum Finset.univ (fun i =>
              star (v i) * Finset.sum Finset.univ (fun j => C i j * v j))
          = Finset.sum Finset.univ (fun i => Finset.sum (Finset.univ.erase b) (fun c =>
              star (v i) * Finset.sum Finset.univ (fun j => E c i j * v j))) := by
              refine Finset.sum_congr rfl (fun i _ => ?_)
              rw [hC_eq, ← Finset.mul_sum]
              congr 1
              simp only [Matrix.sum_apply, Finset.sum_mul]
              exact Finset.sum_comm
        _ = Finset.sum (Finset.univ.erase b) (fun c =>
              Finset.sum Finset.univ (fun i =>
                star (v i) * Finset.sum Finset.univ (fun j => E c i j * v j))) :=
            Finset.sum_comm
    rw [hsum, Complex.re_sum]
    exact Finset.sum_nonneg (fun c _ => hEpos c v)
  have hnonneg : 0 ≤ Complex.re (Matrix.trace (ρ * C)) :=
    re_trace_mul_nonneg hρ1 hρ2 hC2
  have hsub : Matrix.trace (ρ * C) = 1 - Matrix.trace (ρ * E b) := by
    dsimp [C]
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub, hρtr]
  rw [hsub, Complex.sub_re, Complex.one_re] at hnonneg
  linarith

theorem wishpool_solution : wishpool_target_prop := by
  dsimp only [wishpool_target_prop]
  let positive := fun (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) =>
    (∀ i j, A i j = star (A j i)) ∧
      ∀ v : Fin d → ℂ,
        0 ≤ Complex.re (Finset.sum Finset.univ (fun i =>
          star (v i) * Finset.sum Finset.univ (fun j => A i j * v j)))
  let povm := fun (d : ℕ) (E : ZMod 3 → Matrix (Fin d) (Fin d) ℂ) =>
    (∀ b, positive d (E b)) ∧
      Finset.sum Finset.univ E = (1 : Matrix (Fin d) (Fin d) ℂ)
  let fibreSum := fun (d : ℕ) (ρ : ZMod 3 × ZMod 3 → Matrix (Fin d) (Fin d) ℂ)
      (a k : ZMod 3) =>
    Finset.sum ((Finset.univ : Finset (ZMod 3 × ZMod 3)).filter
      (fun x => x.1 + a * x.2 = k)) ρ
  let score := fun (d : ℕ) (ρ : ZMod 3 × ZMod 3 → Matrix (Fin d) (Fin d) ℂ)
      (E₁ E₂ : ZMod 3 → Matrix (Fin d) (Fin d) ℂ) =>
    (1 / 18 : ℝ) * Finset.sum Finset.univ (fun x =>
      Complex.re (Matrix.trace (ρ x * E₁ x.1)) +
      Complex.re (Matrix.trace (ρ x * E₂ x.2)))
  let feasibleScores : Set ℝ := {s |
    ∃ (d : ℕ) (ρ : ZMod 3 × ZMod 3 → Matrix (Fin d) (Fin d) ℂ)
      (E₁ E₂ : ZMod 3 → Matrix (Fin d) (Fin d) ℂ),
      0 < d ∧
      (∀ x, positive d (ρ x) ∧ Matrix.trace (ρ x) = 1) ∧
      povm d E₁ ∧ povm d E₂ ∧
      (∀ (a k : ZMod 3), (a = 1 ∨ a = 2) →
        fibreSum d ρ a k = fibreSum d ρ a 0) ∧
      s = score d ρ E₁ E₂ }
  have hne : feasibleScores.Nonempty := by
    let ρ0 : ZMod 3 × ZMod 3 → Matrix (Fin 1) (Fin 1) ℂ := fun _ => (1 : Matrix (Fin 1) (Fin 1) ℂ)
    let E0 : ZMod 3 → Matrix (Fin 1) (Fin 1) ℂ := fun _ => ((1 / 3 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))
    have hE0_povm : povm 1 E0 := by
      refine ⟨?_, ?_⟩
      · intro b
        refine ⟨?_, ?_⟩
        · intro i j
          fin_cases i; fin_cases j; simp [E0]
        · intro v
          simp [E0]
          nlinarith [sq_nonneg (v 0).re, sq_nonneg (v 0).im]
      · ext i j
        fin_cases i; fin_cases j
        simp [E0, Finset.sum_const]
    refine ⟨score 1 ρ0 E0 E0, 1, ρ0, E0, E0, Nat.zero_lt_one, ?_, hE0_povm, hE0_povm, ?_, rfl⟩
    · intro x
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro i j
        fin_cases i; fin_cases j; simp [ρ0]
      · intro v
        simp [ρ0]
        nlinarith
      · simp [ρ0, Matrix.trace, Matrix.diag]
    · intro a k _
      dsimp [fibreSum, ρ0]
      simp only [Finset.sum_const]
      have hcard : ∀ m : ZMod 3,
          ((Finset.univ : Finset (ZMod 3 × ZMod 3)).filter (fun x => x.1 + a * x.2 = m)).card = 3 := by
        intro m
        have hbij : ((Finset.univ : Finset (ZMod 3 × ZMod 3)).filter (fun x => x.1 + a * x.2 = m)).card =
            (Finset.univ : Finset (ZMod 3)).card := by
          refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
          · intro x _; exact Finset.mem_univ _
          · intro x hx y hy hxy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
            ext
            · rw [hxy] at hx
              exact add_right_cancel (hx.trans hy.symm)
            · exact hxy
          · intro y _
            refine ⟨(m - a * y, y), ?_, rfl⟩
            simp
        rw [hbij, Finset.card_univ, ZMod.card]
      rw [hcard k, hcard 0]
  have hbdd : BddAbove feasibleScores := by
    refine ⟨1, ?_⟩
    rintro s ⟨d, ρ, E₁, E₂, _, hρ, hE₁, hE₂, _, rfl⟩
    dsimp [score]
    have hle : Finset.sum (Finset.univ : Finset (ZMod 3 × ZMod 3)) (fun x =>
        Complex.re (Matrix.trace (ρ x * E₁ x.1)) +
        Complex.re (Matrix.trace (ρ x * E₂ x.2))) ≤
      Finset.sum (Finset.univ : Finset (ZMod 3 × ZMod 3)) (fun _ => (2 : ℝ)) := by
      refine Finset.sum_le_sum (fun x _ => ?_)
      have h1 : Complex.re (Matrix.trace (ρ x * E₁ x.1)) ≤ 1 :=
        re_trace_mul_le_one x.1 (hρ x).1.1 (hρ x).1.2 (hρ x).2 (fun c => (hE₁.1 c).2) hE₁.2
      have h2 : Complex.re (Matrix.trace (ρ x * E₂ x.2)) ≤ 1 :=
        re_trace_mul_le_one x.2 (hρ x).1.1 (hρ x).1.2 (hρ x).2 (fun c => (hE₂.1 c).2) hE₂.2
      linarith
    have hcard : Finset.sum (Finset.univ : Finset (ZMod 3 × ZMod 3)) (fun _ => (2 : ℝ)) = 18 := by
      simp [Finset.sum_const, ZMod.card]
      norm_num
    rw [hcard] at hle
    linarith
  refine ⟨sSup feasibleScores, fun s hs => le_csSup hbdd hs, ?_⟩
  intro ε hε
  exact exists_lt_of_lt_csSup hne (by linarith)
