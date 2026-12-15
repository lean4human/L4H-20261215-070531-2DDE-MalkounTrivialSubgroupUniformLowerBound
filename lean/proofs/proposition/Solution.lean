import Target

open scoped BigOperators ComplexConjugate ComplexOrder Classical MatrixOrder

def MalkounProof.gram {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ∑ k, A i k * conj (A j k)

noncomputable def MalkounProof.feature {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (σ : Equiv.Perm (Fin n)) (f : Fin n → Fin n) : ℂ :=
  ∏ i, A (σ i) (f i)

noncomputable def MalkounProof.subgroupSum {n : ℕ}
    (G : Subgroup (Equiv.Perm (Fin n))) (H : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ∑ σ : G, ∏ i, H (σ.val i) i

theorem MalkounProof.gram_product {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (σ τ : Equiv.Perm (Fin n)) :
    (∏ i, MalkounProof.gram A (σ i) (τ i)) =
      ∑ f : Fin n → Fin n, MalkounProof.feature A σ f * conj (MalkounProof.feature A τ f) := by
  classical
  unfold MalkounProof.gram MalkounProof.feature
  rw [Fintype.prod_sum]
  simp only [map_prod, Finset.prod_mul_distrib]

theorem MalkounProof.cross_gram_square {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (G : Subgroup (Equiv.Perm (Fin n))) :
    MalkounSingleTrivialSubgroup.crossSum G G (MalkounProof.gram A) =
      ∑ f : Fin n → Fin n,
        (∑ σ : G, MalkounProof.feature A σ.val f) *
          conj (∑ σ : G, MalkounProof.feature A σ.val f) := by
  classical
  unfold MalkounSingleTrivialSubgroup.crossSum
  simp only [MalkounProof.gram_product, map_sum, Finset.sum_mul, Finset.mul_sum]
  let t := fun (σ τ : G) (f : Fin n → Fin n) =>
    MalkounProof.feature A σ.val f * conj (MalkounProof.feature A τ.val f)
  change (∑ σ : G, ∑ τ : G, ∑ f, t σ τ f) = ∑ f, ∑ τ : G, ∑ σ : G, t σ τ f
  calc
    _ = ∑ σ : G, ∑ f, ∑ τ : G, t σ τ f := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [Finset.sum_comm]
    _ = ∑ f, ∑ σ : G, ∑ τ : G, t σ τ f := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      rw [Finset.sum_comm]

theorem MalkounProof.cross_self {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (H : Matrix (Fin n) (Fin n) ℂ) :
    MalkounSingleTrivialSubgroup.crossSum G G H = Fintype.card G * MalkounProof.subgroupSum G H := by
  classical
  unfold MalkounSingleTrivialSubgroup.crossSum
  rw [Finset.sum_comm]
  have hsum (τ : G) :
      (∑ σ : G, ∏ i, H (σ.val i) (τ.val i)) = MalkounProof.subgroupSum G H := by
    unfold MalkounProof.subgroupSum
    apply Fintype.sum_equiv (Equiv.mulRight τ⁻¹)
    intro σ
    apply Fintype.prod_equiv τ.val
    intro i
    change H (σ.val i) (τ.val i) = H ((σ.val * τ.val⁻¹) (τ.val i)) (τ.val i)
    simp
  simp only [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem MalkounProof.feature_sum_nonzero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (G : Subgroup (Equiv.Perm (Fin n))) (hrows : ∀ i, ∃ j, A i j ≠ 0) :
    ∃ f : Fin n → Fin n, (∑ σ : G, MalkounProof.feature A σ.val f) ≠ 0 := by
  let support (i : Fin n) := Finset.univ.filter (fun j => A i j ≠ 0)
  have hsupport (i : Fin n) : (support i).Nonempty := by
    obtain ⟨j, hj⟩ := hrows i
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let first (i : Fin n) := (support i).min' (hsupport i)
  have hfirst (i : Fin n) : A i (first i) ≠ 0 :=
    (Finset.mem_filter.mp (Finset.min'_mem (support i) (hsupport i))).2
  have hfirst_le (i j : Fin n) (hj : A i j ≠ 0) : first i ≤ j :=
    Finset.min'_le (support i) j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
  refine ⟨first, ?_⟩
  let value := ∏ i, A i (first i)
  have hvalue : value ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hfirst i
  let good := Finset.univ.filter (fun σ : G => MalkounProof.feature A σ.val first ≠ 0)
  have hgood : good.Nonempty := ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvalue⟩⟩
  have hsame (σ : G) (hs : MalkounProof.feature A σ.val first ≠ 0) :
      MalkounProof.feature A σ.val first = value := by
    have hle (i : Fin n) : (first (σ.val i)).val ≤ (first i).val :=
      hfirst_le _ _ (Finset.prod_ne_zero_iff.mp hs i (Finset.mem_univ _))
    have hsum : (∑ i, (first (σ.val i)).val) = ∑ i, (first i).val :=
      Fintype.sum_equiv σ.val _ _ (fun _ => rfl)
    have heq (i : Fin n) : first (σ.val i) = first i := by
      apply Fin.ext
      by_contra h
      have hstrict := lt_of_le_of_ne (hle i) h
      have := Finset.sum_lt_sum (fun j _ => hle j) ⟨i, Finset.mem_univ _, hstrict⟩
      omega
    unfold MalkounProof.feature value
    apply Fintype.prod_equiv σ.val
    intro i
    rw [heq i]
  calc
    (∑ σ : G, MalkounProof.feature A σ.val first) =
        ∑ σ ∈ good, MalkounProof.feature A σ.val first := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro σ _ hs
      by_contra h
      exact hs (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    _ = ∑ _σ ∈ good, value := by
      apply Finset.sum_congr rfl
      intro σ hσ
      exact hsame σ (Finset.mem_filter.mp hσ).2
    _ = good.card * value := by simp
  exact mul_ne_zero (by exact_mod_cast hgood.card_ne_zero) hvalue

theorem MalkounProof.subgroup_gram_nonnegative {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (G : Subgroup (Equiv.Perm (Fin n))) :
    0 ≤ (MalkounProof.subgroupSum G (MalkounProof.gram A)).re := by
  have h := congrArg Complex.re (MalkounProof.cross_self G (MalkounProof.gram A))
  rw [MalkounProof.cross_gram_square] at h
  simp only [Complex.mul_conj, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  exact nonneg_of_mul_nonneg_right (h ▸ Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) hc

theorem MalkounProof.subgroup_gram_positive {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (G : Subgroup (Equiv.Perm (Fin n)))
    (hrows : ∀ i, ∃ j, A i j ≠ 0) :
    0 < (MalkounProof.subgroupSum G (MalkounProof.gram A)).re := by
  have h := congrArg Complex.re (MalkounProof.cross_self G (MalkounProof.gram A))
  rw [MalkounProof.cross_gram_square] at h
  simp only [Complex.mul_conj, ← Complex.ofReal_sum, Complex.ofReal_re, Complex.mul_re,
    Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero] at h
  obtain ⟨f, hf⟩ := MalkounProof.feature_sum_nonzero A G hrows
  have hp : 0 < ∑ g : Fin n → Fin n, Complex.normSq (∑ σ : G, MalkounProof.feature A σ.val g) :=
    Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ⟨f, Finset.mem_univ _, Complex.normSq_pos.mpr hf⟩
  exact pos_of_mul_pos_right (h ▸ hp) (Nat.cast_nonneg _)

noncomputable def MalkounProof.rowSq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) : ℝ :=
  ∑ j, Complex.normSq (A i j)

theorem MalkounProof.rowSq_nonnegative {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    0 ≤ MalkounProof.rowSq A i := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

theorem MalkounProof.gram_diag {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (i : Fin n) :
    (MalkounProof.gram A i i).re = MalkounProof.rowSq A i := by
  simp only [MalkounProof.gram, MalkounProof.rowSq, Complex.mul_conj, ← Complex.ofReal_sum,
    Complex.ofReal_re]

theorem MalkounProof.uniform_unit_rows {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : Matrix (Fin n) (Fin n) ℂ, (∀ i, MalkounProof.rowSq A i = 1) →
      c ≤ (MalkounProof.subgroupSum G (MalkounProof.gram A)).re := by
  let U : Set (Matrix (Fin n) (Fin n) ℂ) := {A | ∀ i, MalkounProof.rowSq A i = 1}
  have hrow (i : Fin n) : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ =>
      MalkounProof.rowSq A i) := by
    unfold MalkounProof.rowSq
    simp only [← Complex.sq_norm]
    fun_prop
  have hclosed : IsClosed U := by
    change IsClosed {A | ∀ i, MalkounProof.rowSq A i = 1}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (hrow i) continuous_const
  have hcompact : IsCompact U := by
    apply (isCompact_closedBall (0 : ℂ) 1).matrix.of_isClosed_subset hclosed
    intro A hA i j
    have hA' : ∀ i, MalkounProof.rowSq A i = 1 := hA
    have hsingle : Complex.normSq (A i j) ≤ MalkounProof.rowSq A i :=
      Finset.single_le_sum (fun b _ => Complex.normSq_nonneg (A i b)) (Finset.mem_univ j)
    rw [hA' i, ← Complex.sq_norm] at hsingle
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (show ‖A i j‖ ≤ 1 by nlinarith [norm_nonneg (A i j)])
  have hnonempty : U.Nonempty := by
    refine ⟨1, ?_⟩
    intro i
    simp [MalkounProof.rowSq, Matrix.one_apply, apply_ite]
  have hcont : Continuous (fun A : Matrix (Fin n) (Fin n) ℂ =>
      (MalkounProof.subgroupSum G (MalkounProof.gram A)).re) := by
    unfold MalkounProof.subgroupSum MalkounProof.gram
    fun_prop
  obtain ⟨A, hA, hmin⟩ := hcompact.exists_isMinOn hnonempty hcont.continuousOn
  refine ⟨_, MalkounProof.subgroup_gram_positive A G ?_, fun B hB => hmin hB⟩
  intro i
  by_contra! hzero
  have hA' : MalkounProof.rowSq A i = 1 := hA i
  simp [MalkounProof.rowSq, hzero] at hA'

theorem MalkounProof.exists_gram {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (hH : H.PosSemidef) :
    ∃ A : Matrix (Fin n) (Fin n) ℂ, MalkounProof.gram A = H := by
  let A := CFC.sqrt H
  refine ⟨A, ?_⟩
  have hA : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg H)
  have hmul : A * A = H := CFC.sqrt_mul_sqrt_self H (Matrix.nonneg_iff_posSemidef.mpr hH)
  have hg : MalkounProof.gram A = A * A.conjTranspose := by
    ext i j
    simp [MalkounProof.gram, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def]
  rw [hg, hA.isHermitian.eq, hmul]

theorem MalkounProof.scale_gram {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (r : Fin n → ℝ) (u v : Fin n) :
    MalkounProof.gram (fun i j => (r i : ℂ) * B i j) u v =
      (r u : ℂ) * (r v : ℂ) * MalkounProof.gram B u v := by
  unfold MalkounProof.gram
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_mul, Complex.conj_ofReal]
  ring

theorem MalkounProof.scale_subgroup_sum {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ)
    (G : Subgroup (Equiv.Perm (Fin n))) (r : Fin n → ℝ) :
    MalkounProof.subgroupSum G (MalkounProof.gram (fun i j => (r i : ℂ) * B i j)) =
      (↑(∏ i, r i ^ 2) : ℂ) * MalkounProof.subgroupSum G (MalkounProof.gram B) := by
  unfold MalkounProof.subgroupSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [MalkounProof.scale_gram, Finset.prod_mul_distrib, Complex.ofReal_prod,
    Complex.ofReal_pow, Finset.prod_pow]
  have hr : (∏ i, (r (σ.val i) : ℂ)) = ∏ i, (r i : ℂ) :=
    Fintype.prod_equiv σ.val _ _ (fun _ => rfl)
  rw [hr]
  ring

theorem MalkounProof.uniform_subgroup_sum {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : Matrix (Fin n) (Fin n) ℂ, H.PosSemidef →
      c * (∏ i, (H i i).re) ≤ (MalkounProof.subgroupSum G H).re := by
  obtain ⟨c, hc, hcBound⟩ := MalkounProof.uniform_unit_rows G
  refine ⟨c, hc, fun H hH => ?_⟩
  obtain ⟨A, rfl⟩ := MalkounProof.exists_gram H hH
  simp only [MalkounProof.gram_diag]
  by_cases hz : ∃ i, MalkounProof.rowSq A i = 0
  · obtain ⟨i, hi⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi, mul_zero]
    exact MalkounProof.subgroup_gram_nonnegative A G
  · let r (i : Fin n) := Real.sqrt (MalkounProof.rowSq A i)
    let B : Matrix (Fin n) (Fin n) ℂ := fun i j => A i j / (r i : ℂ)
    have hr (i : Fin n) : r i ^ 2 = MalkounProof.rowSq A i :=
      Real.sq_sqrt (MalkounProof.rowSq_nonnegative A i)
    have hr₀ (i : Fin n) : (r i : ℂ) ≠ 0 := by
      have hne : MalkounProof.rowSq A i ≠ 0 := fun hi => hz ⟨i, hi⟩
      have hpos := lt_of_le_of_ne (MalkounProof.rowSq_nonnegative A i) hne.symm
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    have hB (i : Fin n) : MalkounProof.rowSq B i = 1 := by
      change (∑ j, Complex.normSq (A i j / (r i : ℂ))) = 1
      simp only [Complex.normSq_div, Complex.normSq_ofReal, ← Finset.sum_div]
      rw [← pow_two]
      change MalkounProof.rowSq A i / (r i ^ 2) = 1
      rw [hr i, div_self (fun h => hz ⟨i, h⟩)]
    have hA : (fun i j => (r i : ℂ) * B i j) = A := by
      ext i j
      simp [B, mul_div_cancel₀ _ (hr₀ i)]
    have hscale := MalkounProof.scale_subgroup_sum B G r
    rw [hA] at hscale
    simp only [hr] at hscale
    rw [hscale, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [mul_comm c]
    exact mul_le_mul_of_nonneg_left (hcBound B hB)
      (Finset.prod_nonneg fun i _ => MalkounProof.rowSq_nonnegative A i)

theorem wishpool_solution : wishpool_target_prop := by
  classical
  intro n G K h
  rcases h with hG | hK
  · obtain ⟨c, hc, hbound⟩ := MalkounProof.uniform_subgroup_sum K
    refine ⟨c, hc, fun H hH hpsd => ?_⟩
    have hcros : MalkounSingleTrivialSubgroup.crossSum G K H =
        conj (MalkounProof.subgroupSum K H) := by
      unfold MalkounSingleTrivialSubgroup.crossSum MalkounProof.subgroupSum
      trans ∑ τ : K, ∏ i, H i (τ.val i)
      · apply Finset.sum_eq_single (1 : G)
        · intro σ _ hσ
          have hs : σ.val ∈ (⊥ : Subgroup (Equiv.Perm (Fin n))) := hG ▸ σ.property
          exact (hσ (Subtype.ext (Subgroup.mem_bot.mp hs))).elim
        · exact fun hm => (hm (@Finset.mem_univ _ _ _)).elim
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro τ _
      rw [map_prod]
      apply Finset.prod_congr rfl
      intro i _
      have hh := congrFun (congrFun hH.eq i) (τ.val i)
      exact hh.symm
    simpa only [hcros, Complex.conj_re] using hbound H hpsd
  · obtain ⟨c, hc, hbound⟩ := MalkounProof.uniform_subgroup_sum G
    refine ⟨c, hc, fun H _ hpsd => ?_⟩
    have hcros : MalkounSingleTrivialSubgroup.crossSum G K H =
        MalkounProof.subgroupSum G H := by
      unfold MalkounSingleTrivialSubgroup.crossSum MalkounProof.subgroupSum
      refine Finset.sum_congr rfl fun σ _ => ?_
      apply Finset.sum_eq_single (1 : K)
      · intro τ _ hτ
        have ht : τ.val ∈ (⊥ : Subgroup (Equiv.Perm (Fin n))) := hK ▸ τ.property
        exact (hτ (Subtype.ext (Subgroup.mem_bot.mp ht))).elim
      · exact fun hm => (hm (@Finset.mem_univ _ _ _)).elim
    simpa only [hcros] using hbound H hpsd
