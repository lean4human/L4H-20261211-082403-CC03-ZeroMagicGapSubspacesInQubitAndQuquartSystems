import Mathlib
import Target


open scoped ComplexConjugate

/- The permutation calculation adapts the proof in
D5.S3.Quantum.Magic.CepollaroPowerOfTwoZeroMagicGap at
5a8e6f5743baad61e24c8dc57c6f9fbf5528dd1f.
Copyright The Omega Institute. Licensed under Apache-2.0.
Here the contractions are stated directly as finite permutation sums.
-/

def ZeroGap.contraction {H : Type} [Fintype H] (A B : Matrix H H ℂ)
    (σ : Equiv.Perm (Fin 4)) : ℂ :=
  ∑ x : Fin 4 → H, ∏ i, (![A, B, A, B] : Fin 4 → Matrix H H ℂ) i (x i) (x (σ.symm i))



def ZeroGap.matrixPolynomial {H : Type} [Fintype H] (A B : Matrix H H ℂ) : ℂ :=
  let t : Matrix H H ℂ → ℂ := Matrix.trace
  (t A)^2*(t B)^2 + t (A*A)*(t B)^2 + t (B*B)*(t A)^2 +
  4*t (A*B)*t A*t B + t (A*A)*t (B*B) + 2*(t (A*B))^2 +
  4*t (A*A*B)*t B + 4*t (A*B*B)*t A +
  4*t (A*A*B*B) + 2*t (A*B*A*B)



def ZeroGap.perm : Fin 4 × Fin 3 × Fin 2 → Equiv.Perm (Fin 4) := fun z =>
    Equiv.swap 0 z.1 * Equiv.swap 1 ⟨z.2.1.val + 1, by omega⟩ *
      Equiv.swap 2 ⟨z.2.2.val + 2, by omega⟩

theorem ZeroGap.sum_tuple {H : Type} [Fintype H] (p : Equiv.Perm (Fin 4)) (f : (Fin 4 → H) → ℂ) :
      (∑ x, f x) = ∑ i, ∑ j, ∑ k, ∑ l, f (![i,j,k,l] ∘ p) := by
    let q : (H × H × H × H) ≃ (Fin 4 → H) :=
      { toFun := fun z => ![z.1,z.2.1,z.2.2.1,z.2.2.2]
        invFun := fun x => (x 0,x 1,x 2,x 3)
        left_inv := by rintro ⟨i,j,k,l⟩; rfl
        right_inv := by intro x; ext i; fin_cases i <;> rfl }
    calc
      (∑ x, f x) = ∑ z : H × H × H × H,
          f (![z.1,z.2.1,z.2.2.1,z.2.2.2] ∘ p) :=
        ((q.trans (Equiv.arrowCongr p.symm (Equiv.refl (H)))).sum_comp f).symm
      _ = _ := by simp only [Fintype.sum_prod_type]

def ZeroGap.cycleTable {H : Type} [Fintype H] (A B : Matrix H H ℂ) : Fin 4 → Fin 3 → Fin 2 → ℂ :=
  let t : Matrix H H ℂ → ℂ := Matrix.trace
  ![![![(t A)^2 * (t B)^2, t (A*B) * t A * t B], ![t (A*B) * t A * t B, t (A*B*B) * t A], ![t (B*B) * (t A)^2, t (A*B*B) * t A]],
      ![![t (A*B) * t A * t B, (t (A*B))^2], ![t (A*A*B) * t B, t (A*B*A*B)], ![t (A*B*B) * t A, t (A*A*B*B)]],
      ![![t (A*A) * (t B)^2, t (A*A*B) * t B], ![t (A*A*B) * t B, t (A*A*B*B)], ![t (A*A) * t (B*B), t (A*A*B*B)]],
      ![![t (A*B) * t A * t B, t (A*A*B) * t B], ![(t (A*B))^2, t (A*A*B*B)], ![t (A*B*B) * t A, t (A*B*A*B)]]]

theorem ZeroGap.cycle_000 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (0, 0, 0)) = ZeroGap.cycleTable A B 0 0 0 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 0) * B (x 1) (x 1) * A (x 2) (x 2) * B (x 3) (x 3)) = (Matrix.trace A)^2 * (Matrix.trace B)^2
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![3,1,2,0] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A l l * B j j * A k k * B i i) = (Matrix.trace A)^2 * (Matrix.trace B)^2
  simp only [Matrix.trace, Matrix.diag_apply, pow_two,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_001 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (0, 0, 1)) = ZeroGap.cycleTable A B 0 0 1 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 0) * B (x 1) (x 1) * A (x 2) (x 3) * B (x 3) (x 2)) = Matrix.trace (A*B) * Matrix.trace A * Matrix.trace B
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![1,0,2,3] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A j j * B i i * A k l * B l k) = Matrix.trace (A*B) * Matrix.trace A * Matrix.trace B
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_010 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (0, 1, 0)) = ZeroGap.cycleTable A B 0 1 0 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 0) * B (x 1) (x 2) * A (x 2) (x 1) * B (x 3) (x 3)) = Matrix.trace (A*B) * Matrix.trace A * Matrix.trace B
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![1,3,2,0] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A j j * B l k * A k l * B i i) = Matrix.trace (A*B) * Matrix.trace A * Matrix.trace B
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_011 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (0, 1, 1)) = ZeroGap.cycleTable A B 0 1 1 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 0) * B (x 1) (x 3) * A (x 2) (x 1) * B (x 3) (x 2)) = Matrix.trace (A*B*B) * Matrix.trace A
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![0,3,1,2] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A i i * B l k * A j l * B k j) = Matrix.trace (A*B*B) * Matrix.trace A
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_020 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (0, 2, 0)) = ZeroGap.cycleTable A B 0 2 0 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 0) * B (x 1) (x 3) * A (x 2) (x 2) * B (x 3) (x 1)) = Matrix.trace (B*B) * (Matrix.trace A)^2
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![1,2,0,3] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A j j * B k l * A i i * B l k) = Matrix.trace (B*B) * (Matrix.trace A)^2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pow_two,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_021 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (0, 2, 1)) = ZeroGap.cycleTable A B 0 2 1 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 0) * B (x 1) (x 2) * A (x 2) (x 3) * B (x 3) (x 1)) = Matrix.trace (A*B*B) * Matrix.trace A
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![0,2,1,3] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A i i * B k j * A j l * B l k) = Matrix.trace (A*B*B) * Matrix.trace A
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_100 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (1, 0, 0)) = ZeroGap.cycleTable A B 1 0 0 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 1) * B (x 1) (x 0) * A (x 2) (x 2) * B (x 3) (x 3)) = Matrix.trace (A*B) * Matrix.trace A * Matrix.trace B
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![2,3,1,0] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A k l * B l k * A j j * B i i) = Matrix.trace (A*B) * Matrix.trace A * Matrix.trace B
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]


theorem ZeroGap.cycle_101 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (1, 0, 1)) = ZeroGap.cycleTable A B 1 0 1 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 1) * B (x 1) (x 0) * A (x 2) (x 3) * B (x 3) (x 2)) = (Matrix.trace (A*B))^2
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![2,3,0,1] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A k l * B l k * A i j * B j i) = (Matrix.trace (A*B))^2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pow_two,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_110 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (1, 1, 0)) = ZeroGap.cycleTable A B 1 1 0 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 2) * B (x 1) (x 0) * A (x 2) (x 1) * B (x 3) (x 3)) = Matrix.trace (A*A*B) * Matrix.trace B
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![1,2,3,0] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A j l * B k j * A l k * B i i) = Matrix.trace (A*A*B) * Matrix.trace B
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_111 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (1, 1, 1)) = ZeroGap.cycleTable A B 1 1 1 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 3) * B (x 1) (x 0) * A (x 2) (x 1) * B (x 3) (x 2)) = Matrix.trace (A*B*A*B)
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![0,1,2,3] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A i l * B j i * A k j * B l k) = Matrix.trace (A*B*A*B)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_120 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (1, 2, 0)) = ZeroGap.cycleTable A B 1 2 0 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 3) * B (x 1) (x 0) * A (x 2) (x 2) * B (x 3) (x 1)) = Matrix.trace (A*B*B) * Matrix.trace A
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![1,2,0,3] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A j l * B k j * A i i * B l k) = Matrix.trace (A*B*B) * Matrix.trace A
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_121 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (1, 2, 1)) = ZeroGap.cycleTable A B 1 2 1 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 2) * B (x 1) (x 0) * A (x 2) (x 3) * B (x 3) (x 1)) = Matrix.trace (A*A*B*B)
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![0,1,3,2] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A i l * B j i * A l k * B k j) = Matrix.trace (A*A*B*B)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_200 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (2, 0, 0)) = ZeroGap.cycleTable A B 2 0 0 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 2) * B (x 1) (x 1) * A (x 2) (x 0) * B (x 3) (x 3)) = Matrix.trace (A*A) * (Matrix.trace B)^2
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![2,1,3,0] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A k l * B j j * A l k * B i i) = Matrix.trace (A*A) * (Matrix.trace B)^2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pow_two,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_201 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (2, 0, 1)) = ZeroGap.cycleTable A B 2 0 1 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 3) * B (x 1) (x 1) * A (x 2) (x 0) * B (x 3) (x 2)) = Matrix.trace (A*A*B) * Matrix.trace B
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![3,0,1,2] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A l k * B i i * A j l * B k j) = Matrix.trace (A*A*B) * Matrix.trace B
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_210 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (2, 1, 0)) = ZeroGap.cycleTable A B 2 1 0 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 1) * B (x 1) (x 2) * A (x 2) (x 0) * B (x 3) (x 3)) = Matrix.trace (A*A*B) * Matrix.trace B
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![3,2,1,0] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A l k * B k j * A j l * B i i) = Matrix.trace (A*A*B) * Matrix.trace B
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_211 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (2, 1, 1)) = ZeroGap.cycleTable A B 2 1 1 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 1) * B (x 1) (x 3) * A (x 2) (x 0) * B (x 3) (x 2)) = Matrix.trace (A*A*B*B)
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![3,2,0,1] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A l k * B k j * A i l * B j i) = Matrix.trace (A*A*B*B)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_220 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (2, 2, 0)) = ZeroGap.cycleTable A B 2 2 0 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 2) * B (x 1) (x 3) * A (x 2) (x 0) * B (x 3) (x 1)) = Matrix.trace (A*A) * Matrix.trace (B*B)
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![2,0,3,1] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A k l * B i j * A l k * B j i) = Matrix.trace (A*A) * Matrix.trace (B*B)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_221 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (2, 2, 1)) = ZeroGap.cycleTable A B 2 2 1 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 3) * B (x 1) (x 2) * A (x 2) (x 0) * B (x 3) (x 1)) = Matrix.trace (A*A*B*B)
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![3,1,0,2] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A l k * B j i * A i l * B k j) = Matrix.trace (A*A*B*B)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_300 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (3, 0, 0)) = ZeroGap.cycleTable A B 3 0 0 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 3) * B (x 1) (x 1) * A (x 2) (x 2) * B (x 3) (x 0)) = Matrix.trace (A*B) * Matrix.trace A * Matrix.trace B
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![2,0,1,3] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A k l * B i i * A j j * B l k) = Matrix.trace (A*B) * Matrix.trace A * Matrix.trace B
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_301 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (3, 0, 1)) = ZeroGap.cycleTable A B 3 0 1 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 2) * B (x 1) (x 1) * A (x 2) (x 3) * B (x 3) (x 0)) = Matrix.trace (A*A*B) * Matrix.trace B
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![1,0,3,2] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A j l * B i i * A l k * B k j) = Matrix.trace (A*A*B) * Matrix.trace B
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_310 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (3, 1, 0)) = ZeroGap.cycleTable A B 3 1 0 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 3) * B (x 1) (x 2) * A (x 2) (x 1) * B (x 3) (x 0)) = (Matrix.trace (A*B))^2
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![2,1,0,3] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A k l * B j i * A i j * B l k) = (Matrix.trace (A*B))^2
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pow_two,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_311 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (3, 1, 1)) = ZeroGap.cycleTable A B 3 1 1 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 2) * B (x 1) (x 3) * A (x 2) (x 1) * B (x 3) (x 0)) = Matrix.trace (A*A*B*B)
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![0,2,3,1] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A i l * B k j * A l k * B j i) = Matrix.trace (A*A*B*B)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_320 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (3, 2, 0)) = ZeroGap.cycleTable A B 3 2 0 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 1) * B (x 1) (x 3) * A (x 2) (x 2) * B (x 3) (x 0)) = Matrix.trace (A*B*B) * Matrix.trace A
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![1,3,0,2] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A j l * B l k * A i i * B k j) = Matrix.trace (A*B*B) * Matrix.trace A
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  all_goals repeat' (apply Finset.sum_congr rfl; intro _ _)
  all_goals ring


theorem ZeroGap.cycle_321 {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    ZeroGap.contraction A B (ZeroGap.perm (3, 2, 1)) = ZeroGap.cycleTable A B 3 2 1 := by
  classical
  unfold ZeroGap.contraction
  simp only [Fin.prod_univ_four]
  change (∑ x : Fin 4 → H, A (x 0) (x 1) * B (x 1) (x 2) * A (x 2) (x 3) * B (x 3) (x 0)) = Matrix.trace (A*B*A*B)
  rw [ZeroGap.sum_tuple (Equiv.ofBijective ![0,3,2,1] (by decide))]
  change (∑ i : H, ∑ j : H, ∑ k : H, ∑ l : H,
    A i l * B l k * A k j * B j i) = Matrix.trace (A*B*A*B)
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul]


theorem ZeroGap.contraction_sum {H : Type} [Fintype H] (A B : Matrix H H ℂ) :
    (∑ σ : Equiv.Perm (Fin 4), ZeroGap.contraction A B σ) =
      ZeroGap.matrixPolynomial A B := by
  classical
  have hp : Function.Bijective ZeroGap.perm := by decide
  have htable (i : Fin 4) (j : Fin 3) (k : Fin 2) :
      ZeroGap.contraction A B (ZeroGap.perm (i,j,k)) = ZeroGap.cycleTable A B i j k := by
    fin_cases i <;> fin_cases j <;> fin_cases k
    · exact ZeroGap.cycle_000 A B
    · exact ZeroGap.cycle_001 A B
    · exact ZeroGap.cycle_010 A B
    · exact ZeroGap.cycle_011 A B
    · exact ZeroGap.cycle_020 A B
    · exact ZeroGap.cycle_021 A B
    · exact ZeroGap.cycle_100 A B
    · exact ZeroGap.cycle_101 A B
    · exact ZeroGap.cycle_110 A B
    · exact ZeroGap.cycle_111 A B
    · exact ZeroGap.cycle_120 A B
    · exact ZeroGap.cycle_121 A B
    · exact ZeroGap.cycle_200 A B
    · exact ZeroGap.cycle_201 A B
    · exact ZeroGap.cycle_210 A B
    · exact ZeroGap.cycle_211 A B
    · exact ZeroGap.cycle_220 A B
    · exact ZeroGap.cycle_221 A B
    · exact ZeroGap.cycle_300 A B
    · exact ZeroGap.cycle_301 A B
    · exact ZeroGap.cycle_310 A B
    · exact ZeroGap.cycle_311 A B
    · exact ZeroGap.cycle_320 A B
    · exact ZeroGap.cycle_321 A B
  rw [← hp.sum_comp (ZeroGap.contraction A B)]
  simp only [Fintype.sum_prod_type, htable]
  simp [ZeroGap.cycleTable, ZeroGap.matrixPolynomial, Fin.sum_univ_succ]
  ring

def ZeroGap.digit (d x i : ℕ) : ℕ := x / (d ^ i) % d

def ZeroGap.shift (d n a x : ℕ) : ℕ :=
  ((List.range n).map (fun i => ((ZeroGap.digit d a i + ZeroGap.digit d x i) % d) * d ^ i)).sum

def ZeroGap.phase (d n b x : ℕ) : GaussianInt :=
  let exponent := ((List.range n).map (fun i => ZeroGap.digit d b i * ZeroGap.digit d x i)).sum
  let root : GaussianInt := if d = 2 then -1 else ⟨0, 1⟩
  root ^ exponent

def ZeroGap.support (d s j : ℕ) : List (ℕ × ℤ) :=
  if d = 2 then [(j, 1)]
  else if s = 3 then [((([0, 2, 8] : List ℕ)[j]!), 1)]
  else
    let y := 2 * (j % 2)
    if j < 2 then [(4 + y, 1)]
    else if j < 4 then [(12 + y, 1)]
    else [(y, 1), (8 + y, -1)]

def ZeroGap.matrixEntry (d n s a b i j : ℕ) : GaussianInt :=
  ((ZeroGap.support d s j).map (fun (y, v) =>
    ((ZeroGap.support d s i).map (fun (x, u) =>
      if ZeroGap.shift d n a y = x then (↑(u * v) : GaussianInt) * ZeroGap.phase d n b y
      else 0)).sum)).sum

def ZeroGap.forward (d n s a b i j : ℕ) : GaussianInt :=
  (↑(2 / (ZeroGap.support d s i).length) : GaussianInt) * ZeroGap.matrixEntry d n s a b i j

def ZeroGap.backward (d n s a b i j : ℕ) : GaussianInt :=
  (↑(2 / (ZeroGap.support d s i).length) : GaussianInt) * star (ZeroGap.matrixEntry d n s a b j i)

def ZeroGap.matmul (s : ℕ) (A B : ℕ → ℕ → GaussianInt) (i j : ℕ) : GaussianInt :=
  ((List.range s).map (fun k => A i k * B k j)).sum

def ZeroGap.trace (s : ℕ) (A : ℕ → ℕ → GaussianInt) : GaussianInt :=
  ((List.range s).map (fun i => A i i)).sum

def ZeroGap.cache (s : ℕ) (A : ℕ → ℕ → GaussianInt) : ℕ → ℕ → GaussianInt :=
  let values := (List.range s).map (fun i => (List.range s).map (A i))
  fun i j => (values.getD i []).getD j 0

def ZeroGap.numerator (s : ℕ) (A B : ℕ → ℕ → GaussianInt) : GaussianInt :=
  let A := ZeroGap.cache s A
  let B := ZeroGap.cache s B
  let m := ZeroGap.trace s A
  let n := ZeroGap.trace s B
  let A2 := ZeroGap.cache s (ZeroGap.matmul s A A)
  let B2 := ZeroGap.cache s (ZeroGap.matmul s B B)
  let AB := ZeroGap.cache s (ZeroGap.matmul s A B)
  let a := ZeroGap.trace s A2
  let b := ZeroGap.trace s B2
  let c := ZeroGap.trace s AB
  m^2*n^2 + a*n^2 + b*m^2 + 4*c*m*n + a*b + 2*c^2
    + 4*ZeroGap.trace s (ZeroGap.matmul s A2 B)*n
    + 4*ZeroGap.trace s (ZeroGap.matmul s A B2)*m
    + 2*ZeroGap.trace s (ZeroGap.matmul s AB AB)
    + 4*ZeroGap.trace s (ZeroGap.matmul s A2 B2)

def ZeroGap.rowSum (d n s a : ℕ) : GaussianInt :=
  ((List.range (d^n)).map (fun b => ZeroGap.numerator s
    (ZeroGap.forward d n s a b) (ZeroGap.backward d n s a b))).sum


theorem ZeroGap.list_range_sum {R : Type*} [AddCommMonoid R] (s : ℕ) (f : ℕ → R) :
    ((List.range s).map f).sum = ∑ i : Fin s, f i.val := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      Fin.sum_univ_castSucc, ih]
    rfl

def ZeroGap.complexMatrix (s : ℕ) (A : ℕ → ℕ → GaussianInt) : Matrix (Fin s) (Fin s) ℂ :=
  fun i j => (A i.val j.val : ℂ)

theorem ZeroGap.cache_matrix (s : ℕ) (A : ℕ → ℕ → GaussianInt) :
    ZeroGap.complexMatrix s (ZeroGap.cache s A) = ZeroGap.complexMatrix s A := by
  ext i j
  unfold ZeroGap.complexMatrix ZeroGap.cache
  have hi : i.val < ((List.range s).map (fun i => (List.range s).map (A i))).length := by
    simp
  rw [List.getD_eq_getElem _ [] hi]
  simp only [List.getElem_map, List.getElem_range]
  have hj : j.val < ((List.range s).map (A i.val)).length := by simp
  rw [List.getD_eq_getElem _ 0 hj]
  simp

theorem ZeroGap.mul_matrix (s : ℕ) (A B : ℕ → ℕ → GaussianInt) :
    ZeroGap.complexMatrix s (ZeroGap.matmul s A B) =
      ZeroGap.complexMatrix s A * ZeroGap.complexMatrix s B := by
  ext i j
  simp only [ZeroGap.complexMatrix, ZeroGap.matmul, Matrix.mul_apply,
    ZeroGap.list_range_sum]
  change GaussianInt.toComplex (∑ k : Fin s, A i.val k.val * B k.val j.val) = _
  simp

theorem ZeroGap.trace_matrix (s : ℕ) (A : ℕ → ℕ → GaussianInt) :
    (ZeroGap.trace s A : ℂ) = Matrix.trace (ZeroGap.complexMatrix s A) := by
  rw [ZeroGap.trace, ZeroGap.list_range_sum]
  simp [Matrix.trace, ZeroGap.complexMatrix]

theorem ZeroGap.numerator_matrix (s : ℕ) (A B : ℕ → ℕ → GaussianInt) :
    (ZeroGap.numerator s A B : ℂ) =
      ZeroGap.matrixPolynomial (ZeroGap.complexMatrix s A) (ZeroGap.complexMatrix s B) := by
  simp only [ZeroGap.numerator, ZeroGap.matrixPolynomial, GaussianInt.toComplex_add,
    GaussianInt.toComplex_mul, map_pow GaussianInt.toComplex, map_ofNat GaussianInt.toComplex,
    ZeroGap.trace_matrix, ZeroGap.mul_matrix, ZeroGap.cache_matrix]
  simp [mul_assoc]
  ring
def ZeroGap.column (d s j x : ℕ) : GaussianInt :=
  ((ZeroGap.support d s j).map (fun p => if p.1 = x then (p.2 : GaussianInt) else 0)).sum

def ZeroGap.W (d n s : ℕ) : Matrix (Fin (d^n)) (Fin s) GaussianInt :=
  fun x j => ZeroGap.column d s j.val x.val

def ZeroGap.displacement (d n a b x y : ℕ) : GaussianInt :=
  if ZeroGap.shift d n a y = x then ZeroGap.phase d n b y else 0

def ZeroGap.D (d n : ℕ) (a b : Fin (d^n)) :
    Matrix (Fin (d^n)) (Fin (d^n)) GaussianInt :=
  fun x y => ZeroGap.displacement d n a.val b.val x.val y.val

theorem ZeroGap.sum_list_delta {R : Type*} [CommSemiring R] (m : ℕ)
    (support : List (ℕ × R)) (fits : ∀ p ∈ support, p.1 < m) (f : ℕ → R) :
    (∑ x : Fin m, ((support.map (fun p => if p.1 = x.val then p.2 else 0)).sum) * f x.val) =
      (support.map (fun p => p.2 * f p.1)).sum := by
  classical
  induction support with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, add_mul, Finset.sum_add_distrib]
    rw [ih (fun q hq => fits q (List.mem_cons_of_mem _ hq))]
    congr 1
    have hp := fits p (List.mem_cons_self ..)
    rw [Finset.sum_eq_single (⟨p.1, hp⟩ : Fin m)]
    · simp
    · intro x _ hx
      have hne : p.1 ≠ x.val := fun h => hx (Fin.ext h.symm)
      simp [hne]
    · simp

theorem ZeroGap.column_star (d s j x : ℕ) :
    star (ZeroGap.column d s j x) = ZeroGap.column d s j x := by
  unfold ZeroGap.column
  induction ZeroGap.support d s j with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.sum_cons, star_add, ih]
    split <;> simp

theorem ZeroGap.raw_entry (d n s : ℕ) (a b : Fin (d^n)) (i j : Fin s)
    (fits : ∀ y : Fin s, ∀ p ∈ ZeroGap.support d s y.val, p.1 < d^n) :
    (Matrix.conjTranspose (ZeroGap.W d n s) * ZeroGap.D d n a b * ZeroGap.W d n s) i j =
      ZeroGap.matrixEntry d n s a.val b.val i.val j.val := by
  classical
  simp only [Matrix.mul_apply, Finset.sum_mul, Matrix.conjTranspose_apply,
    ZeroGap.W, ZeroGap.D, ZeroGap.column_star]
  have column_sum (j : Fin s) (f : ℕ → GaussianInt) :
      (∑ y : Fin (d^n), ZeroGap.column d s j.val y.val * f y.val) =
        ((ZeroGap.support d s j.val).map (fun p => (p.2 : GaussianInt) * f p.1)).sum := by
    simpa [ZeroGap.column, List.map_map, Function.comp_def] using
      (ZeroGap.sum_list_delta (d^n) ((ZeroGap.support d s j.val).map
        (fun p => (p.1, (p.2 : GaussianInt)))) (by
          intro p hp
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
          exact fits j q hq) f)
  have inner (y : ℕ) :
      (∑ x : Fin (d^n), ZeroGap.column d s i.val x.val *
        ZeroGap.displacement d n a.val b.val x.val y) =
          ((ZeroGap.support d s i.val).map (fun p => (p.2 : GaussianInt) *
            ZeroGap.displacement d n a.val b.val p.1 y)).sum :=
    column_sum i (fun x => ZeroGap.displacement d n a.val b.val x y)
  simp_rw [← Finset.sum_mul, inner]
  rw [show (∑ y : Fin (d^n), ((ZeroGap.support d s i.val).map (fun p => (p.2 : GaussianInt) *
      ZeroGap.displacement d n a.val b.val p.1 y.val)).sum * ZeroGap.column d s j.val y.val) =
      ∑ y : Fin (d^n), ZeroGap.column d s j.val y.val * ((ZeroGap.support d s i.val).map (fun p =>
        (p.2 : GaussianInt) * ZeroGap.displacement d n a.val b.val p.1 y.val)).sum by
      apply Finset.sum_congr rfl; intro y hy; apply mul_comm,
    column_sum j (fun y => ((ZeroGap.support d s i.val).map (fun p =>
        (p.2 : GaussianInt) * ZeroGap.displacement d n a.val b.val p.1 y)).sum)]
  unfold ZeroGap.matrixEntry
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rcases p with ⟨y, v⟩
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro q hq
  simp only [ZeroGap.displacement]
  split
  · simp only [Int.cast_mul]
    ring
  · simp
def ZeroGap.castMatrix {I J : Type*} (A : Matrix I J GaussianInt) : Matrix I J ℂ :=
  fun i j => (A i j : ℂ)

theorem ZeroGap.cast_mul {I J K : Type*} [Fintype J]
    (A : Matrix I J GaussianInt) (B : Matrix J K GaussianInt) :
    ZeroGap.castMatrix (A * B) = ZeroGap.castMatrix A * ZeroGap.castMatrix B := by
  ext i j
  simp only [ZeroGap.castMatrix, Matrix.mul_apply]
  simp

theorem ZeroGap.cast_adjoint {I J : Type*} (A : Matrix I J GaussianInt) :
    ZeroGap.castMatrix A.conjTranspose = (ZeroGap.castMatrix A).conjTranspose := by
  ext i j
  simp [ZeroGap.castMatrix, Matrix.conjTranspose_apply, GaussianInt.toComplex_star]

def ZeroGap.normalize {I J : Type*} (W : Matrix I J ℂ) (r : J → ℝ) : Matrix I J ℂ :=
  fun x j => W x j * (r j : ℂ)

theorem ZeroGap.normalized_entry {I J : Type*} [Fintype I]
    (W : Matrix I J ℂ) (r : J → ℝ) (D : Matrix I I ℂ) (i j : J) :
    ((ZeroGap.normalize W r).conjTranspose * D * ZeroGap.normalize W r) i j =
      (r i : ℂ) * (r j : ℂ) * (W.conjTranspose * D * W) i j := by
  simp only [ZeroGap.normalize, Matrix.mul_apply, Matrix.conjTranspose_apply, star_mul,
    Finset.sum_mul, Finset.mul_sum]
  have hreal : star (r i : ℂ) = (r i : ℂ) := Complex.conj_ofReal _
  simp only [hreal]
  apply Finset.sum_congr rfl
  intro x hx
  apply Finset.sum_congr rfl
  intro y hy
  ring

def ZeroGap.directContraction {J : Type*} [Fintype J]
    (A B : Matrix J J ℂ) (σ : Equiv.Perm (Fin 4)) : ℂ :=
  ∑ x : Fin 4 → J, ∏ j, (![A, B, A, B] : Fin 4 → Matrix J J ℂ) j (x j) (x (σ j))

theorem ZeroGap.direct_sum {J : Type} [Fintype J] (A B : Matrix J J ℂ) :
    (∑ σ : Equiv.Perm (Fin 4), ZeroGap.directContraction A B σ) =
      ZeroGap.matrixPolynomial A B := by
  have h : (∑ σ : Equiv.Perm (Fin 4), ZeroGap.directContraction A B σ) =
      ∑ σ : Equiv.Perm (Fin 4), ZeroGap.contraction A B σ :=
    Fintype.sum_equiv (Equiv.inv _) _ _ (by intro σ; rfl)
  rw [h, ZeroGap.contraction_sum]

open scoped BigOperators

theorem ZeroGap.balance_weights {I R : Type*}
    [CommMonoid R] (w : I → R) (C : Fin 4 → I → I → R)
    (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → I) :
    (∏ j, w (x j) * w (x (σ j)) * C j (x j) (x (σ j))) =
      ∏ j, w (x j) ^ 2 * C j (x j) (x (σ j)) := by
  simp only [Finset.prod_mul_distrib, pow_two]
  rw [Equiv.prod_comp σ (fun i => w (x i))]

theorem ZeroGap.restore_weights {I R : Type*} [CommMonoid R]
    (w : I → R) (C : Fin 4 → I → I → R)
    (σ : Equiv.Perm (Fin 4)) (x : Fin 4 → I) (c : R) :
    (∏ j, c * w (x j) ^ 2 * C j (x j) (x (σ j))) =
      c ^ 4 * ∏ j, w (x j) * w (x (σ j)) * C j (x j) (x (σ j)) := by
  calc
    _ = c ^ 4 * ∏ j, w (x j) ^ 2 * C j (x j) (x (σ j)) := by
      simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        mul_assoc]
    _ = _ := by rw [ZeroGap.balance_weights]
def ZeroGap.leftScale {J : Type*} (r : J → ℂ) (A : Matrix J J ℂ) : Matrix J J ℂ :=
  fun i j => 2 * (r i)^2 * A i j

def ZeroGap.bothScale {J : Type*} (r : J → ℂ) (A : Matrix J J ℂ) : Matrix J J ℂ :=
  fun i j => r i * r j * A i j

theorem ZeroGap.scaledContraction {J : Type*} [Fintype J]
    (r : J → ℂ) (A B : Matrix J J ℂ) (σ : Equiv.Perm (Fin 4)) :
    ZeroGap.directContraction (ZeroGap.leftScale r A) (ZeroGap.leftScale r B) σ =
      16 * ZeroGap.directContraction (ZeroGap.bothScale r A) (ZeroGap.bothScale r B) σ := by
  simp only [ZeroGap.directContraction, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hleft :
      ∀ k : Fin 4, ∀ i j : J,
        (![ZeroGap.leftScale r A, ZeroGap.leftScale r B,
          ZeroGap.leftScale r A, ZeroGap.leftScale r B] : Fin 4 → Matrix J J ℂ) k i j =
        2 * (r i)^2 * (![A,B,A,B] : Fin 4 → Matrix J J ℂ) k i j := by
    intro k i j
    fin_cases k <;> rfl
  have hright :
      ∀ k : Fin 4, ∀ i j : J,
        (![ZeroGap.bothScale r A, ZeroGap.bothScale r B,
          ZeroGap.bothScale r A, ZeroGap.bothScale r B] : Fin 4 → Matrix J J ℂ) k i j =
        r i * r j * (![A,B,A,B] : Fin 4 → Matrix J J ℂ) k i j := by
    intro k i j
    fin_cases k <;> rfl
  simp_rw [hleft, hright]
  simpa only [show (2 : ℂ)^4 = 16 by norm_num] using ZeroGap.restore_weights r (fun k i j =>
    (![A,B,A,B] : Fin 4 → Matrix J J ℂ) k i j) σ x (2 : ℂ)

theorem ZeroGap.scaledPolynomials {J : Type} [Fintype J]
    (r : J → ℂ) (A B : Matrix J J ℂ) :
    ZeroGap.matrixPolynomial (ZeroGap.leftScale r A) (ZeroGap.leftScale r B) =
      16 * ZeroGap.matrixPolynomial (ZeroGap.bothScale r A) (ZeroGap.bothScale r B) := by
  rw [← ZeroGap.direct_sum, ← ZeroGap.direct_sum]
  simp only [Finset.mul_sum, ZeroGap.scaledContraction]
noncomputable def ZeroGap.root (d : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))

theorem ZeroGap.root_two : ZeroGap.root 2 = -1 := by
  unfold ZeroGap.root
  rw [show 2 * (Real.pi : ℂ) * Complex.I / ((2 : ℕ) : ℂ) = (Real.pi : ℂ) * Complex.I by
    norm_num; ring]
  exact Complex.exp_pi_mul_I

theorem ZeroGap.root_four : ZeroGap.root 4 = Complex.I := by
  unfold ZeroGap.root
  rw [show 2 * (Real.pi : ℂ) * Complex.I / ((4 : ℕ) : ℂ) =
      (Real.pi : ℂ) / 2 * Complex.I by norm_num; ring]
  exact Complex.exp_pi_div_two_mul_I

def ZeroGap.decode (d n : ℕ) (hd : 0 < d) (x : Fin (d^n)) (i : Fin n) : Fin d :=
  ⟨ZeroGap.digit d x.val i.val, Nat.mod_lt _ hd⟩

def ZeroGap.condition (d n : ℕ) (hd : 0 < d)
    (a x y : Fin (d^n)) (j : Fin n) : Prop :=
  ((ZeroGap.decode d n hd y j).val + (ZeroGap.decode d n hd a j).val) % d =
    (ZeroGap.decode d n hd x j).val

instance ZeroGap.conditionDec (d n : ℕ) (hd : 0 < d)
    (a x y : Fin (d^n)) (j : Fin n) :
    Decidable (ZeroGap.condition d n hd a x y j) :=
  show Decidable (_ = _) from inferInstance

theorem ZeroGap.cast_phase (d n : ℕ) (hd : 0 < d) (h : d = 2 ∨ d = 4)
    (b y : Fin (d^n)) :
    (ZeroGap.phase d n b.val y.val : ℂ) =
      ZeroGap.root d ^ (∑ i : Fin n, (ZeroGap.decode d n hd b i).val *
        (ZeroGap.decode d n hd y i).val) := by
  unfold ZeroGap.phase
  rw [ZeroGap.list_range_sum]
  change GaussianInt.toComplex
    ((if d = 2 then -1 else (⟨0, 1⟩ : GaussianInt)) ^ _) = _
  rw [map_pow]
  congr 1
  rcases h with rfl | rfl
  · simp [ZeroGap.root_two]
  · simp [ZeroGap.root_four, GaussianInt.toComplex_def']

noncomputable def ZeroGap.exactWeyl (d n : ℕ) (a b : Fin n → Fin d) :
    Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
  Matrix.of (fun x y => ∏ j : Fin n,
    if ((y j).val + (a j).val) % d = (x j).val then
      ZeroGap.root d ^ ((b j).val * (y j).val)
    else 0)

theorem ZeroGap.cast_displacement (d n : ℕ) (hd : 0 < d) (h : d = 2 ∨ d = 4)
    (a b x y : Fin (d^n))
    (check : ZeroGap.shift d n a.val y.val = x.val ↔
      ∀ j, ZeroGap.condition d n hd a x y j) :
    ZeroGap.castMatrix (ZeroGap.D d n a b) x y =
      ZeroGap.exactWeyl d n (ZeroGap.decode d n hd a) (ZeroGap.decode d n hd b)
        (ZeroGap.decode d n hd x) (ZeroGap.decode d n hd y) := by
  unfold ZeroGap.castMatrix ZeroGap.D ZeroGap.displacement ZeroGap.exactWeyl
  simp only [Matrix.of_apply]
  by_cases hs : ZeroGap.shift d n a.val y.val = x.val
  · rw [ite_eq_left hs, ZeroGap.cast_phase d n hd h]
    calc
      _ = ∏ j : Fin n, ZeroGap.root d ^
          ((ZeroGap.decode d n hd b j).val * (ZeroGap.decode d n hd y j).val) :=
        (Finset.prod_pow_eq_pow_sum Finset.univ _ _).symm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j _
        exact (ite_eq_left (check.mp hs j)).symm
  · rw [ite_eq_right hs, GaussianInt.toComplex_zero]
    obtain ⟨j, hj⟩ : ∃ j, ¬ ZeroGap.condition d n hd a x y j := by
      by_contra! hw
      exact hs (check.mpr hw)
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact ite_eq_right hj

theorem ZeroGap.shift_two_three (a x y : Fin 8) :
    ZeroGap.shift 2 3 a.val y.val = x.val ↔ ∀ j, ZeroGap.condition 2 3 (by decide) a x y j := by
  fin_cases a <;> revert x y <;> decide

theorem ZeroGap.shift_two_four (a x y : Fin 16) :
    ZeroGap.shift 2 4 a.val y.val = x.val ↔ ∀ j, ZeroGap.condition 2 4 (by decide) a x y j := by
  fin_cases a <;> revert x y <;> decide

theorem ZeroGap.shift_four_two (a x y : Fin 16) :
    ZeroGap.shift 4 2 a.val y.val = x.val ↔ ∀ j, ZeroGap.condition 4 2 (by decide) a x y j := by
  fin_cases a <;> revert x y <;> decide
noncomputable def ZeroGap.digitEquiv (d n : ℕ) (hd : 0 < d)
    (bij : Function.Bijective (ZeroGap.decode d n hd)) :
    Fin (d^n) ≃ (Fin n → Fin d) :=
  Equiv.ofBijective (ZeroGap.decode d n hd) bij

theorem ZeroGap.decode_bij_23 : Function.Bijective (ZeroGap.decode 2 3 (by decide)) := by decide
theorem ZeroGap.decode_bij_24 : Function.Bijective (ZeroGap.decode 2 4 (by decide)) := by decide
theorem ZeroGap.decode_bij_42 : Function.Bijective (ZeroGap.decode 4 2 (by decide)) := by decide

def ZeroGap.size (d s : ℕ) (j : Fin s) : ℕ := (ZeroGap.support d s j.val).length

noncomputable def ZeroGap.weight (d s : ℕ) (j : Fin s) : ℝ :=
  (Real.sqrt (ZeroGap.size d s j : ℝ))⁻¹

theorem ZeroGap.weight_square (d s : ℕ) (j : Fin s) (hs : 0 < ZeroGap.size d s j) :
    (ZeroGap.weight d s j : ℂ)^2 = (ZeroGap.size d s j : ℂ)⁻¹ := by
  have hs' : (0 : ℝ) ≤ (ZeroGap.size d s j : ℝ) := by positivity
  unfold ZeroGap.weight
  push_cast
  rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hs']
  simp

theorem ZeroGap.scale_coeff (d s : ℕ) (j : Fin s)
    (hs : ZeroGap.size d s j = 1 ∨ ZeroGap.size d s j = 2) :
    ((2 / ZeroGap.size d s j : ℕ) : ℂ) = 2 * (ZeroGap.weight d s j : ℂ)^2 := by
  rw [ZeroGap.weight_square d s j (by omega)]
  rcases hs with hs | hs <;> norm_num [hs]

def ZeroGap.gram (d n s : ℕ) : Matrix (Fin s) (Fin s) GaussianInt :=
  (ZeroGap.W d n s).conjTranspose * ZeroGap.W d n s

theorem ZeroGap.normalized_isometry (d n s : ℕ)
    (sizes : ∀ j : Fin s, ZeroGap.size d s j = 1 ∨ ZeroGap.size d s j = 2)
    (h : ∀ i j : Fin s, ZeroGap.gram d n s i j =
      if i = j then (ZeroGap.size d s i : GaussianInt) else 0) :
    (ZeroGap.normalize (ZeroGap.castMatrix (ZeroGap.W d n s)) (ZeroGap.weight d s)).conjTranspose *
      ZeroGap.normalize (ZeroGap.castMatrix (ZeroGap.W d n s)) (ZeroGap.weight d s) = 1 := by
  let W := ZeroGap.castMatrix (ZeroGap.W d n s)
  let r := ZeroGap.weight d s
  ext i j
  have eq : ((ZeroGap.normalize W r).conjTranspose * ZeroGap.normalize W r) i j =
      (r i : ℂ) * (r j : ℂ) * (W.conjTranspose * W) i j := by
    simpa only [Matrix.mul_one] using ZeroGap.normalized_entry W r 1 i j
  rw [eq, Matrix.one_apply]
  have raw : (W.conjTranspose * W) i j =
      ((ZeroGap.gram d n s i j : GaussianInt) : ℂ) := by
    change _ = ZeroGap.castMatrix (ZeroGap.gram d n s) i j
    rw [ZeroGap.gram, ZeroGap.cast_mul, ZeroGap.cast_adjoint]
  rw [raw, h i j]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, map_natCast]
    rw [← pow_two]
    change (ZeroGap.weight d s i : ℂ)^2 * _ = _
    rw [ZeroGap.weight_square d s i (by have := sizes i; omega)]
    exact inv_mul_cancel₀ (by exact_mod_cast (show ZeroGap.size d s i ≠ 0 by have := sizes i; omega))
  · simp [hij]

theorem ZeroGap.forward_matrix (d n s : ℕ) (a b : Fin (d^n))
    (fits : ∀ j : Fin s, ∀ p ∈ ZeroGap.support d s j.val, p.1 < d^n)
    (sizes : ∀ j : Fin s, ZeroGap.size d s j = 1 ∨ ZeroGap.size d s j = 2) :
    ZeroGap.complexMatrix s (ZeroGap.forward d n s a.val b.val) =
      ZeroGap.leftScale (fun j => (ZeroGap.weight d s j : ℂ))
        (ZeroGap.castMatrix
          ((ZeroGap.W d n s).conjTranspose * ZeroGap.D d n a b * ZeroGap.W d n s)) := by
  ext i j
  simp only [ZeroGap.complexMatrix, ZeroGap.forward,
    GaussianInt.toComplex_mul, ZeroGap.leftScale, ZeroGap.castMatrix]
  rw [ZeroGap.raw_entry d n s a b i j fits]
  change GaussianInt.toComplex (↑(2 / ZeroGap.size d s i) : GaussianInt) * _ = _
  rw [map_natCast GaussianInt.toComplex, ZeroGap.scale_coeff d s i (sizes i)]
theorem ZeroGap.backward_matrix (d n s : ℕ) (a b : Fin (d^n))
    (fits : ∀ j : Fin s, ∀ p ∈ ZeroGap.support d s j.val, p.1 < d^n)
    (sizes : ∀ j : Fin s, ZeroGap.size d s j = 1 ∨ ZeroGap.size d s j = 2) :
    ZeroGap.complexMatrix s (ZeroGap.backward d n s a.val b.val) =
      ZeroGap.leftScale (fun j => (ZeroGap.weight d s j : ℂ))
        (ZeroGap.castMatrix
          ((ZeroGap.W d n s).conjTranspose * ZeroGap.D d n a b * ZeroGap.W d n s)).conjTranspose := by
  ext i j
  simp only [ZeroGap.complexMatrix, ZeroGap.backward, GaussianInt.toComplex_mul,
    GaussianInt.toComplex_star, ZeroGap.leftScale, ZeroGap.castMatrix, Matrix.conjTranspose_apply]
  rw [ZeroGap.raw_entry d n s a b j i fits]
  change GaussianInt.toComplex (↑(2 / ZeroGap.size d s i) : GaussianInt) * _ = _
  rw [map_natCast GaussianInt.toComplex, ZeroGap.scale_coeff d s i (sizes i)]
  rfl

theorem ZeroGap.numerator_compressed (d n s : ℕ) (a b : Fin (d^n))
    (fits : ∀ j : Fin s, ∀ p ∈ ZeroGap.support d s j.val, p.1 < d^n)
    (sizes : ∀ j : Fin s, ZeroGap.size d s j = 1 ∨ ZeroGap.size d s j = 2) :
    let V := ZeroGap.normalize (ZeroGap.castMatrix (ZeroGap.W d n s)) (ZeroGap.weight d s)
    let C := V.conjTranspose * ZeroGap.castMatrix (ZeroGap.D d n a b) * V
    (ZeroGap.numerator s (ZeroGap.forward d n s a.val b.val)
      (ZeroGap.backward d n s a.val b.val) : ℂ) =
      16 * ZeroGap.matrixPolynomial C C.conjTranspose := by
  let W := ZeroGap.castMatrix (ZeroGap.W d n s)
  let r := ZeroGap.weight d s
  let Q := ZeroGap.castMatrix (ZeroGap.D d n a b)
  let B := ZeroGap.castMatrix
    ((ZeroGap.W d n s).conjTranspose * ZeroGap.D d n a b * ZeroGap.W d n s)
  let V := ZeroGap.normalize W r
  let C := V.conjTranspose * Q * V
  change _ = 16 * ZeroGap.matrixPolynomial C C.conjTranspose
  have hB : B = W.conjTranspose * Q * W := by
    simp only [B, W, Q, ZeroGap.cast_mul, ZeroGap.cast_adjoint]
  have hC : ZeroGap.bothScale (fun j => (r j : ℂ)) B = C := by
    ext i j
    rw [hB]
    exact (ZeroGap.normalized_entry W r Q i j).symm
  have hAdj : ZeroGap.bothScale (fun j => (r j : ℂ)) B.conjTranspose = C.conjTranspose := by
    rw [← hC]
    ext i j
    simp only [ZeroGap.bothScale, Matrix.conjTranspose_apply, star_mul]
    have hr (j : Fin s) : star (r j : ℂ) = (r j : ℂ) := Complex.conj_ofReal _
    rw [hr, hr]
    ring
  rw [ZeroGap.numerator_matrix, ZeroGap.forward_matrix d n s a b fits sizes,
    ZeroGap.backward_matrix d n s a b fits sizes]
  change ZeroGap.matrixPolynomial (ZeroGap.leftScale (fun j => (r j : ℂ)) B)
    (ZeroGap.leftScale (fun j => (r j : ℂ)) B.conjTranspose) = _
  rw [ZeroGap.scaledPolynomials, hC, hAdj]
noncomputable def ZeroGap.closure (d n s : ℕ) (score : ℂ) : Prop :=
  ∃ V : Matrix (Fin n → Fin d) (Fin s) ℂ,
    V.conjTranspose * V = 1 ∧
    (∑ p : (Fin n → Fin d) × (Fin n → Fin d),
      let C := V.conjTranspose * ZeroGap.exactWeyl d n p.1 p.2 * V
      (∑ σ : Equiv.Perm (Fin 4), ZeroGap.directContraction C C.conjTranspose σ) /
        (24 * (Nat.choose (s+3) 4 : ℂ))) / (d : ℂ)^n = score

theorem ZeroGap.reindexed_compression {I K J : Type*}
    [Fintype I] [Fintype K] (e : I ≃ K) (U : Matrix I J ℂ) (D : Matrix I I ℂ) :
    (U.submatrix e.symm id).conjTranspose * D.submatrix e.symm e.symm * U.submatrix e.symm id =
      U.conjTranspose * D * U := by
  simp only [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

theorem ZeroGap.reindexed_isometry {I K J : Type*}
    [Fintype I] [Fintype K] (e : I ≃ K) (U : Matrix I J ℂ) :
    (U.submatrix e.symm id).conjTranspose * U.submatrix e.symm id = U.conjTranspose * U := by
  simp only [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_id_id]

theorem ZeroGap.weyl_reindex (d n : ℕ) (hd : 0 < d) (hroot : d = 2 ∨ d = 4)
    (bij : Function.Bijective (ZeroGap.decode d n hd))
    (check : ∀ a x y : Fin (d^n), ZeroGap.shift d n a.val y.val = x.val ↔
      ∀ j, ZeroGap.condition d n hd a x y j)
    (a b : Fin (d^n)) :
    let e := ZeroGap.digitEquiv d n hd bij
    ZeroGap.exactWeyl d n (e a) (e b) =
      (ZeroGap.castMatrix (ZeroGap.D d n a b)).submatrix e.symm e.symm := by
  let e := ZeroGap.digitEquiv d n hd bij
  change ZeroGap.exactWeyl d n (e a) (e b) = _
  ext x y
  have hc := ZeroGap.cast_displacement d n hd hroot a b (e.symm x) (e.symm y)
    (check a (e.symm x) (e.symm y))
  change _ = ZeroGap.castMatrix (ZeroGap.D d n a b) (e.symm x) (e.symm y)
  rw [hc]
  change ZeroGap.exactWeyl d n (e a) (e b) x y =
    ZeroGap.exactWeyl d n (e a) (e b) (e (e.symm x)) (e (e.symm y))
  rw [e.apply_symm_apply, e.apply_symm_apply]

theorem ZeroGap.certified_term (d n s : ℕ) (a b : Fin (d^n)) (coeff : ℂ)
    (fits : ∀ j : Fin s, ∀ p ∈ ZeroGap.support d s j.val, p.1 < d^n)
    (sizes : ∀ j : Fin s, ZeroGap.size d s j = 1 ∨ ZeroGap.size d s j = 2) :
    let U := ZeroGap.normalize (ZeroGap.castMatrix (ZeroGap.W d n s)) (ZeroGap.weight d s)
    let C := U.conjTranspose * ZeroGap.castMatrix (ZeroGap.D d n a b) * U
    (∑ σ : Equiv.Perm (Fin 4), ZeroGap.directContraction C C.conjTranspose σ) / coeff =
      (ZeroGap.numerator s (ZeroGap.forward d n s a.val b.val)
        (ZeroGap.backward d n s a.val b.val) : ℂ) / (16 * coeff) := by
  dsimp only
  rw [ZeroGap.direct_sum, ZeroGap.numerator_compressed d n s a b fits sizes]
  rw [← div_div, mul_div_cancel_left₀ _ (by norm_num : (16 : ℂ) ≠ 0)]

theorem ZeroGap.sum_certificate_rows (d n s : ℕ) (den : ℂ) :
    (∑ a : Fin (d^n), ∑ b : Fin (d^n),
      (ZeroGap.numerator s (ZeroGap.forward d n s a.val b.val)
        (ZeroGap.backward d n s a.val b.val) : ℂ) / den) =
    ((∑ a : Fin (d^n), ZeroGap.rowSum d n s a.val) : ℂ) / den := by
  simp only [← Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [ZeroGap.rowSum, ZeroGap.list_range_sum, map_sum GaussianInt.toComplex]

theorem ZeroGap.certify (d n s : ℕ) (score : ℂ)
    (hd : 0 < d) (hroot : d = 2 ∨ d = 4)
    (bij : Function.Bijective (ZeroGap.decode d n hd))
    (check : ∀ a x y : Fin (d^n), ZeroGap.shift d n a.val y.val = x.val ↔
      ∀ j, ZeroGap.condition d n hd a x y j)
    (fits : ∀ j : Fin s, ∀ p ∈ ZeroGap.support d s j.val, p.1 < d^n)
    (sizes : ∀ j : Fin s, ZeroGap.size d s j = 1 ∨ ZeroGap.size d s j = 2)
    (gram : ∀ i j : Fin s, ZeroGap.gram d n s i j =
      if i = j then (ZeroGap.size d s i : GaussianInt) else 0)
    (total : ((∑ a : Fin (d^n), ZeroGap.rowSum d n s a.val) : ℂ) /
      (16 * (24 * (Nat.choose (s+3) 4 : ℂ)) * (d : ℂ)^n) = score) :
    ZeroGap.closure d n s score := by
  let e := ZeroGap.digitEquiv d n hd bij
  let U := ZeroGap.normalize (ZeroGap.castMatrix (ZeroGap.W d n s)) (ZeroGap.weight d s)
  let V : Matrix (Fin n → Fin d) (Fin s) ℂ := U.submatrix e.symm id
  refine ⟨V, ?_, ?_⟩
  · exact (ZeroGap.reindexed_isometry e U).trans
      (ZeroGap.normalized_isometry d n s sizes gram)
  let coeff := (24 * (Nat.choose (s+3) 4 : ℂ))
  let f := fun p : (Fin n → Fin d) × (Fin n → Fin d) =>
    let C := V.conjTranspose * ZeroGap.exactWeyl d n p.1 p.2 * V
    (∑ σ : Equiv.Perm (Fin 4), ZeroGap.directContraction C C.conjTranspose σ) / coeff
  change (∑ p, f p) / (d : ℂ)^n = score
  rw [← (Equiv.prodCongr e e).sum_comp f, Fintype.sum_prod_type]
  have hsum :
      (∑ a : Fin (d^n), ∑ b : Fin (d^n), f (e a, e b)) =
      ∑ a : Fin (d^n), ∑ b : Fin (d^n),
        (ZeroGap.numerator s (ZeroGap.forward d n s a.val b.val)
          (ZeroGap.backward d n s a.val b.val) : ℂ) / (16 * coeff) := by
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    have hw := ZeroGap.weyl_reindex d n hd hroot bij check a b
    change ZeroGap.exactWeyl d n (e a) (e b) = _ at hw
    unfold f
    rw [hw, ZeroGap.reindexed_compression e U]
    exact ZeroGap.certified_term d n s a b coeff fits sizes
  change (∑ a : Fin (d^n), ∑ b : Fin (d^n), f (e a, e b)) / (d : ℂ)^n = score
  rw [hsum, ZeroGap.sum_certificate_rows, div_div]
  exact total

def ZeroGap.rows233 : Fin 8 → GaussianInt := ![18432, 3072, 3072, 3072, 0, 0, 0, 0]
theorem ZeroGap.rows233_at_0 : ZeroGap.rowSum 2 3 3 0 = ZeroGap.rows233 0 := by decide
theorem ZeroGap.rows233_at_1 : ZeroGap.rowSum 2 3 3 1 = ZeroGap.rows233 1 := by decide
theorem ZeroGap.rows233_at_2 : ZeroGap.rowSum 2 3 3 2 = ZeroGap.rows233 2 := by decide
theorem ZeroGap.rows233_at_3 : ZeroGap.rowSum 2 3 3 3 = ZeroGap.rows233 3 := by decide
theorem ZeroGap.rows233_at_4 : ZeroGap.rowSum 2 3 3 4 = ZeroGap.rows233 4 := by decide
theorem ZeroGap.rows233_at_5 : ZeroGap.rowSum 2 3 3 5 = ZeroGap.rows233 5 := by decide
theorem ZeroGap.rows233_at_6 : ZeroGap.rowSum 2 3 3 6 = ZeroGap.rows233 6 := by decide
theorem ZeroGap.rows233_at_7 : ZeroGap.rowSum 2 3 3 7 = ZeroGap.rows233 7 := by decide
theorem ZeroGap.rows233_check (a : Fin 8) : ZeroGap.rowSum 2 3 3 a.val = ZeroGap.rows233 a := by
  fin_cases a
  · exact ZeroGap.rows233_at_0
  · exact ZeroGap.rows233_at_1
  · exact ZeroGap.rows233_at_2
  · exact ZeroGap.rows233_at_3
  · exact ZeroGap.rows233_at_4
  · exact ZeroGap.rows233_at_5
  · exact ZeroGap.rows233_at_6
  · exact ZeroGap.rows233_at_7
theorem ZeroGap.rows233_total : (∑ a : Fin 8, ZeroGap.rows233 a) = 27648 := by decide

def ZeroGap.rows236 : Fin 8 → GaussianInt := ![73728, 18432, 9216, 9216, 9216, 9216, 9216, 9216]
theorem ZeroGap.rows236_at_0 : ZeroGap.rowSum 2 3 6 0 = ZeroGap.rows236 0 := by decide
theorem ZeroGap.rows236_at_1 : ZeroGap.rowSum 2 3 6 1 = ZeroGap.rows236 1 := by decide
theorem ZeroGap.rows236_at_2 : ZeroGap.rowSum 2 3 6 2 = ZeroGap.rows236 2 := by decide
theorem ZeroGap.rows236_at_3 : ZeroGap.rowSum 2 3 6 3 = ZeroGap.rows236 3 := by decide
theorem ZeroGap.rows236_at_4 : ZeroGap.rowSum 2 3 6 4 = ZeroGap.rows236 4 := by decide
theorem ZeroGap.rows236_at_5 : ZeroGap.rowSum 2 3 6 5 = ZeroGap.rows236 5 := by decide
theorem ZeroGap.rows236_at_6 : ZeroGap.rowSum 2 3 6 6 = ZeroGap.rows236 6 := by decide
theorem ZeroGap.rows236_at_7 : ZeroGap.rowSum 2 3 6 7 = ZeroGap.rows236 7 := by decide
theorem ZeroGap.rows236_check (a : Fin 8) : ZeroGap.rowSum 2 3 6 a.val = ZeroGap.rows236 a := by
  fin_cases a
  · exact ZeroGap.rows236_at_0
  · exact ZeroGap.rows236_at_1
  · exact ZeroGap.rows236_at_2
  · exact ZeroGap.rows236_at_3
  · exact ZeroGap.rows236_at_4
  · exact ZeroGap.rows236_at_5
  · exact ZeroGap.rows236_at_6
  · exact ZeroGap.rows236_at_7
theorem ZeroGap.rows236_total : (∑ a : Fin 8, ZeroGap.rows236 a) = 147456 := by decide

def ZeroGap.rows243 : Fin 16 → GaussianInt := ![36864, 6144, 6144, 6144, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
theorem ZeroGap.rows243_at_0 : ZeroGap.rowSum 2 4 3 0 = ZeroGap.rows243 0 := by decide
theorem ZeroGap.rows243_at_1 : ZeroGap.rowSum 2 4 3 1 = ZeroGap.rows243 1 := by decide
theorem ZeroGap.rows243_at_2 : ZeroGap.rowSum 2 4 3 2 = ZeroGap.rows243 2 := by decide
theorem ZeroGap.rows243_at_3 : ZeroGap.rowSum 2 4 3 3 = ZeroGap.rows243 3 := by decide
theorem ZeroGap.rows243_at_4 : ZeroGap.rowSum 2 4 3 4 = ZeroGap.rows243 4 := by decide
theorem ZeroGap.rows243_at_5 : ZeroGap.rowSum 2 4 3 5 = ZeroGap.rows243 5 := by decide
theorem ZeroGap.rows243_at_6 : ZeroGap.rowSum 2 4 3 6 = ZeroGap.rows243 6 := by decide
theorem ZeroGap.rows243_at_7 : ZeroGap.rowSum 2 4 3 7 = ZeroGap.rows243 7 := by decide
theorem ZeroGap.rows243_at_8 : ZeroGap.rowSum 2 4 3 8 = ZeroGap.rows243 8 := by decide
theorem ZeroGap.rows243_at_9 : ZeroGap.rowSum 2 4 3 9 = ZeroGap.rows243 9 := by decide
theorem ZeroGap.rows243_at_10 : ZeroGap.rowSum 2 4 3 10 = ZeroGap.rows243 10 := by decide
theorem ZeroGap.rows243_at_11 : ZeroGap.rowSum 2 4 3 11 = ZeroGap.rows243 11 := by decide
theorem ZeroGap.rows243_at_12 : ZeroGap.rowSum 2 4 3 12 = ZeroGap.rows243 12 := by decide
theorem ZeroGap.rows243_at_13 : ZeroGap.rowSum 2 4 3 13 = ZeroGap.rows243 13 := by decide
theorem ZeroGap.rows243_at_14 : ZeroGap.rowSum 2 4 3 14 = ZeroGap.rows243 14 := by decide
theorem ZeroGap.rows243_at_15 : ZeroGap.rowSum 2 4 3 15 = ZeroGap.rows243 15 := by decide
theorem ZeroGap.rows243_check (a : Fin 16) : ZeroGap.rowSum 2 4 3 a.val = ZeroGap.rows243 a := by
  fin_cases a
  · exact ZeroGap.rows243_at_0
  · exact ZeroGap.rows243_at_1
  · exact ZeroGap.rows243_at_2
  · exact ZeroGap.rows243_at_3
  · exact ZeroGap.rows243_at_4
  · exact ZeroGap.rows243_at_5
  · exact ZeroGap.rows243_at_6
  · exact ZeroGap.rows243_at_7
  · exact ZeroGap.rows243_at_8
  · exact ZeroGap.rows243_at_9
  · exact ZeroGap.rows243_at_10
  · exact ZeroGap.rows243_at_11
  · exact ZeroGap.rows243_at_12
  · exact ZeroGap.rows243_at_13
  · exact ZeroGap.rows243_at_14
  · exact ZeroGap.rows243_at_15
theorem ZeroGap.rows243_total : (∑ a : Fin 16, ZeroGap.rows243 a) = 55296 := by decide

def ZeroGap.rows246 : Fin 16 → GaussianInt := ![147456, 36864, 18432, 18432, 18432, 18432, 18432, 18432, 0, 0, 0, 0, 0, 0, 0, 0]
theorem ZeroGap.rows246_at_0 : ZeroGap.rowSum 2 4 6 0 = ZeroGap.rows246 0 := by decide
theorem ZeroGap.rows246_at_1 : ZeroGap.rowSum 2 4 6 1 = ZeroGap.rows246 1 := by decide
theorem ZeroGap.rows246_at_2 : ZeroGap.rowSum 2 4 6 2 = ZeroGap.rows246 2 := by decide
theorem ZeroGap.rows246_at_3 : ZeroGap.rowSum 2 4 6 3 = ZeroGap.rows246 3 := by decide
theorem ZeroGap.rows246_at_4 : ZeroGap.rowSum 2 4 6 4 = ZeroGap.rows246 4 := by decide
theorem ZeroGap.rows246_at_5 : ZeroGap.rowSum 2 4 6 5 = ZeroGap.rows246 5 := by decide
theorem ZeroGap.rows246_at_6 : ZeroGap.rowSum 2 4 6 6 = ZeroGap.rows246 6 := by decide
theorem ZeroGap.rows246_at_7 : ZeroGap.rowSum 2 4 6 7 = ZeroGap.rows246 7 := by decide
theorem ZeroGap.rows246_at_8 : ZeroGap.rowSum 2 4 6 8 = ZeroGap.rows246 8 := by decide
theorem ZeroGap.rows246_at_9 : ZeroGap.rowSum 2 4 6 9 = ZeroGap.rows246 9 := by decide
theorem ZeroGap.rows246_at_10 : ZeroGap.rowSum 2 4 6 10 = ZeroGap.rows246 10 := by decide
theorem ZeroGap.rows246_at_11 : ZeroGap.rowSum 2 4 6 11 = ZeroGap.rows246 11 := by decide
theorem ZeroGap.rows246_at_12 : ZeroGap.rowSum 2 4 6 12 = ZeroGap.rows246 12 := by decide
theorem ZeroGap.rows246_at_13 : ZeroGap.rowSum 2 4 6 13 = ZeroGap.rows246 13 := by decide
theorem ZeroGap.rows246_at_14 : ZeroGap.rowSum 2 4 6 14 = ZeroGap.rows246 14 := by decide
theorem ZeroGap.rows246_at_15 : ZeroGap.rowSum 2 4 6 15 = ZeroGap.rows246 15 := by decide
theorem ZeroGap.rows246_check (a : Fin 16) : ZeroGap.rowSum 2 4 6 a.val = ZeroGap.rows246 a := by
  fin_cases a
  · exact ZeroGap.rows246_at_0
  · exact ZeroGap.rows246_at_1
  · exact ZeroGap.rows246_at_2
  · exact ZeroGap.rows246_at_3
  · exact ZeroGap.rows246_at_4
  · exact ZeroGap.rows246_at_5
  · exact ZeroGap.rows246_at_6
  · exact ZeroGap.rows246_at_7
  · exact ZeroGap.rows246_at_8
  · exact ZeroGap.rows246_at_9
  · exact ZeroGap.rows246_at_10
  · exact ZeroGap.rows246_at_11
  · exact ZeroGap.rows246_at_12
  · exact ZeroGap.rows246_at_13
  · exact ZeroGap.rows246_at_14
  · exact ZeroGap.rows246_at_15
theorem ZeroGap.rows246_total : (∑ a : Fin 16, ZeroGap.rows246 a) = 294912 := by decide

def ZeroGap.rows423 : Fin 16 → GaussianInt := ![36864, 0, 6144, 0, 0, 0, 0, 0, 6144, 0, 6144, 0, 0, 0, 0, 0]
theorem ZeroGap.rows423_at_0 : ZeroGap.rowSum 4 2 3 0 = ZeroGap.rows423 0 := by decide
theorem ZeroGap.rows423_at_1 : ZeroGap.rowSum 4 2 3 1 = ZeroGap.rows423 1 := by decide
theorem ZeroGap.rows423_at_2 : ZeroGap.rowSum 4 2 3 2 = ZeroGap.rows423 2 := by decide
theorem ZeroGap.rows423_at_3 : ZeroGap.rowSum 4 2 3 3 = ZeroGap.rows423 3 := by decide
theorem ZeroGap.rows423_at_4 : ZeroGap.rowSum 4 2 3 4 = ZeroGap.rows423 4 := by decide
theorem ZeroGap.rows423_at_5 : ZeroGap.rowSum 4 2 3 5 = ZeroGap.rows423 5 := by decide
theorem ZeroGap.rows423_at_6 : ZeroGap.rowSum 4 2 3 6 = ZeroGap.rows423 6 := by decide
theorem ZeroGap.rows423_at_7 : ZeroGap.rowSum 4 2 3 7 = ZeroGap.rows423 7 := by decide
theorem ZeroGap.rows423_at_8 : ZeroGap.rowSum 4 2 3 8 = ZeroGap.rows423 8 := by decide
theorem ZeroGap.rows423_at_9 : ZeroGap.rowSum 4 2 3 9 = ZeroGap.rows423 9 := by decide
theorem ZeroGap.rows423_at_10 : ZeroGap.rowSum 4 2 3 10 = ZeroGap.rows423 10 := by decide
theorem ZeroGap.rows423_at_11 : ZeroGap.rowSum 4 2 3 11 = ZeroGap.rows423 11 := by decide
theorem ZeroGap.rows423_at_12 : ZeroGap.rowSum 4 2 3 12 = ZeroGap.rows423 12 := by decide
theorem ZeroGap.rows423_at_13 : ZeroGap.rowSum 4 2 3 13 = ZeroGap.rows423 13 := by decide
theorem ZeroGap.rows423_at_14 : ZeroGap.rowSum 4 2 3 14 = ZeroGap.rows423 14 := by decide
theorem ZeroGap.rows423_at_15 : ZeroGap.rowSum 4 2 3 15 = ZeroGap.rows423 15 := by decide
theorem ZeroGap.rows423_check (a : Fin 16) : ZeroGap.rowSum 4 2 3 a.val = ZeroGap.rows423 a := by
  fin_cases a
  · exact ZeroGap.rows423_at_0
  · exact ZeroGap.rows423_at_1
  · exact ZeroGap.rows423_at_2
  · exact ZeroGap.rows423_at_3
  · exact ZeroGap.rows423_at_4
  · exact ZeroGap.rows423_at_5
  · exact ZeroGap.rows423_at_6
  · exact ZeroGap.rows423_at_7
  · exact ZeroGap.rows423_at_8
  · exact ZeroGap.rows423_at_9
  · exact ZeroGap.rows423_at_10
  · exact ZeroGap.rows423_at_11
  · exact ZeroGap.rows423_at_12
  · exact ZeroGap.rows423_at_13
  · exact ZeroGap.rows423_at_14
  · exact ZeroGap.rows423_at_15
theorem ZeroGap.rows423_total : (∑ a : Fin 16, ZeroGap.rows423 a) = 55296 := by decide

def ZeroGap.rows426 : Fin 16 → GaussianInt := ![125952, 0, 27648, 0, 18432, 0, 18432, 0, 39936, 0, 27648, 0, 18432, 0, 18432, 0]
theorem ZeroGap.rows426_at_0 : ZeroGap.rowSum 4 2 6 0 = ZeroGap.rows426 0 := by decide
theorem ZeroGap.rows426_at_1 : ZeroGap.rowSum 4 2 6 1 = ZeroGap.rows426 1 := by decide
theorem ZeroGap.rows426_at_2 : ZeroGap.rowSum 4 2 6 2 = ZeroGap.rows426 2 := by decide
theorem ZeroGap.rows426_at_3 : ZeroGap.rowSum 4 2 6 3 = ZeroGap.rows426 3 := by decide
theorem ZeroGap.rows426_at_4 : ZeroGap.rowSum 4 2 6 4 = ZeroGap.rows426 4 := by decide
theorem ZeroGap.rows426_at_5 : ZeroGap.rowSum 4 2 6 5 = ZeroGap.rows426 5 := by decide
theorem ZeroGap.rows426_at_6 : ZeroGap.rowSum 4 2 6 6 = ZeroGap.rows426 6 := by decide
theorem ZeroGap.rows426_at_7 : ZeroGap.rowSum 4 2 6 7 = ZeroGap.rows426 7 := by decide
theorem ZeroGap.rows426_at_8 : ZeroGap.rowSum 4 2 6 8 = ZeroGap.rows426 8 := by decide
theorem ZeroGap.rows426_at_9 : ZeroGap.rowSum 4 2 6 9 = ZeroGap.rows426 9 := by decide
theorem ZeroGap.rows426_at_10 : ZeroGap.rowSum 4 2 6 10 = ZeroGap.rows426 10 := by decide
theorem ZeroGap.rows426_at_11 : ZeroGap.rowSum 4 2 6 11 = ZeroGap.rows426 11 := by decide
theorem ZeroGap.rows426_at_12 : ZeroGap.rowSum 4 2 6 12 = ZeroGap.rows426 12 := by decide
theorem ZeroGap.rows426_at_13 : ZeroGap.rowSum 4 2 6 13 = ZeroGap.rows426 13 := by decide
theorem ZeroGap.rows426_at_14 : ZeroGap.rowSum 4 2 6 14 = ZeroGap.rows426 14 := by decide
theorem ZeroGap.rows426_at_15 : ZeroGap.rowSum 4 2 6 15 = ZeroGap.rows426 15 := by decide
theorem ZeroGap.rows426_check (a : Fin 16) : ZeroGap.rowSum 4 2 6 a.val = ZeroGap.rows426 a := by
  fin_cases a
  · exact ZeroGap.rows426_at_0
  · exact ZeroGap.rows426_at_1
  · exact ZeroGap.rows426_at_2
  · exact ZeroGap.rows426_at_3
  · exact ZeroGap.rows426_at_4
  · exact ZeroGap.rows426_at_5
  · exact ZeroGap.rows426_at_6
  · exact ZeroGap.rows426_at_7
  · exact ZeroGap.rows426_at_8
  · exact ZeroGap.rows426_at_9
  · exact ZeroGap.rows426_at_10
  · exact ZeroGap.rows426_at_11
  · exact ZeroGap.rows426_at_12
  · exact ZeroGap.rows426_at_13
  · exact ZeroGap.rows426_at_14
  · exact ZeroGap.rows426_at_15
theorem ZeroGap.rows426_total : (∑ a : Fin 16, ZeroGap.rows426 a) = 294912 := by decide

theorem ZeroGap.contraction_as_target (s : ℕ) (C : Matrix (Fin s) (Fin s) ℂ) (σ : Equiv.Perm (Fin 4)) :
    ZeroGap.directContraction C C.conjTranspose σ =
      ∑ x : Fin 4 → Fin s, ∏ j : Fin 4,
        if j.val % 2 = 0 then C (x j) (x (σ j)) else star (C (x (σ j)) (x j)) := by
  unfold ZeroGap.directContraction
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.prod_congr rfl
  intro j _
  fin_cases j <;> rfl

theorem ZeroGap.fits233 (j : Fin 3) :
    ∀ p ∈ ZeroGap.support 2 3 j.val, p.1 < 8 := by
  fin_cases j <;> simp [ZeroGap.support]

theorem ZeroGap.sizes233 (j : Fin 3) :
    ZeroGap.size 2 3 j = 1 ∨ ZeroGap.size 2 3 j = 2 := by
  fin_cases j <;> decide

theorem ZeroGap.gram233 (i j : Fin 3) :
    ZeroGap.gram 2 3 3 i j =
      if i = j then (ZeroGap.size 2 3 i : GaussianInt) else 0 := by
  fin_cases i <;> fin_cases j <;> decide

theorem ZeroGap.score233 : ZeroGap.closure 2 3 3 (3 / 5) := by
  refine ZeroGap.certify 2 3 3 _ (by decide) (by decide) ZeroGap.decode_bij_23
    ZeroGap.shift_two_three
    ZeroGap.fits233 ZeroGap.sizes233 ZeroGap.gram233 ?_
  change ((∑ a : Fin 8, ZeroGap.rowSum 2 3 3 a.val) : ℂ) / _ = _
  simp only [ZeroGap.rows233_check]
  rw [← map_sum GaussianInt.toComplex, ZeroGap.rows233_total, map_ofNat GaussianInt.toComplex]
  norm_num [show Nat.choose 6 4 = 15 by decide]

theorem ZeroGap.fits236 (j : Fin 6) :
    ∀ p ∈ ZeroGap.support 2 6 j.val, p.1 < 8 := by
  fin_cases j <;> simp [ZeroGap.support]

theorem ZeroGap.sizes236 (j : Fin 6) :
    ZeroGap.size 2 6 j = 1 ∨ ZeroGap.size 2 6 j = 2 := by
  fin_cases j <;> decide

theorem ZeroGap.gram236 (i j : Fin 6) :
    ZeroGap.gram 2 3 6 i j =
      if i = j then (ZeroGap.size 2 6 i : GaussianInt) else 0 := by
  fin_cases i <;> fin_cases j <;> decide

theorem ZeroGap.score236 : ZeroGap.closure 2 3 6 (8 / 21) := by
  refine ZeroGap.certify 2 3 6 _ (by decide) (by decide) ZeroGap.decode_bij_23
    ZeroGap.shift_two_three
    ZeroGap.fits236 ZeroGap.sizes236 ZeroGap.gram236 ?_
  change ((∑ a : Fin 8, ZeroGap.rowSum 2 3 6 a.val) : ℂ) / _ = _
  simp only [ZeroGap.rows236_check]
  rw [← map_sum GaussianInt.toComplex, ZeroGap.rows236_total, map_ofNat GaussianInt.toComplex]
  norm_num [show Nat.choose 9 4 = 126 by decide]

theorem ZeroGap.fits243 (j : Fin 3) :
    ∀ p ∈ ZeroGap.support 2 3 j.val, p.1 < 16 := by
  fin_cases j <;> simp [ZeroGap.support]

theorem ZeroGap.sizes243 (j : Fin 3) :
    ZeroGap.size 2 3 j = 1 ∨ ZeroGap.size 2 3 j = 2 := by
  fin_cases j <;> decide

theorem ZeroGap.gram243 (i j : Fin 3) :
    ZeroGap.gram 2 4 3 i j =
      if i = j then (ZeroGap.size 2 3 i : GaussianInt) else 0 := by
  fin_cases i <;> fin_cases j <;> decide

theorem ZeroGap.score243 : ZeroGap.closure 2 4 3 (3 / 5) := by
  refine ZeroGap.certify 2 4 3 _ (by decide) (by decide) ZeroGap.decode_bij_24
    ZeroGap.shift_two_four
    ZeroGap.fits243 ZeroGap.sizes243 ZeroGap.gram243 ?_
  change ((∑ a : Fin 16, ZeroGap.rowSum 2 4 3 a.val) : ℂ) / _ = _
  simp only [ZeroGap.rows243_check]
  rw [← map_sum GaussianInt.toComplex, ZeroGap.rows243_total, map_ofNat GaussianInt.toComplex]
  norm_num [show Nat.choose 6 4 = 15 by decide]

theorem ZeroGap.fits246 (j : Fin 6) :
    ∀ p ∈ ZeroGap.support 2 6 j.val, p.1 < 16 := by
  fin_cases j <;> simp [ZeroGap.support]

theorem ZeroGap.sizes246 (j : Fin 6) :
    ZeroGap.size 2 6 j = 1 ∨ ZeroGap.size 2 6 j = 2 := by
  fin_cases j <;> decide

theorem ZeroGap.gram246 (i j : Fin 6) :
    ZeroGap.gram 2 4 6 i j =
      if i = j then (ZeroGap.size 2 6 i : GaussianInt) else 0 := by
  fin_cases i <;> fin_cases j <;> decide

theorem ZeroGap.score246 : ZeroGap.closure 2 4 6 (8 / 21) := by
  refine ZeroGap.certify 2 4 6 _ (by decide) (by decide) ZeroGap.decode_bij_24
    ZeroGap.shift_two_four
    ZeroGap.fits246 ZeroGap.sizes246 ZeroGap.gram246 ?_
  change ((∑ a : Fin 16, ZeroGap.rowSum 2 4 6 a.val) : ℂ) / _ = _
  simp only [ZeroGap.rows246_check]
  rw [← map_sum GaussianInt.toComplex, ZeroGap.rows246_total, map_ofNat GaussianInt.toComplex]
  norm_num [show Nat.choose 9 4 = 126 by decide]

theorem ZeroGap.fits423 (j : Fin 3) :
    ∀ p ∈ ZeroGap.support 4 3 j.val, p.1 < 16 := by
  fin_cases j <;> simp [ZeroGap.support]

theorem ZeroGap.sizes423 (j : Fin 3) :
    ZeroGap.size 4 3 j = 1 ∨ ZeroGap.size 4 3 j = 2 := by
  fin_cases j <;> decide

theorem ZeroGap.gram423 (i j : Fin 3) :
    ZeroGap.gram 4 2 3 i j =
      if i = j then (ZeroGap.size 4 3 i : GaussianInt) else 0 := by
  fin_cases i <;> fin_cases j <;> decide

theorem ZeroGap.score423 : ZeroGap.closure 4 2 3 (3 / 5) := by
  refine ZeroGap.certify 4 2 3 _ (by decide) (by decide) ZeroGap.decode_bij_42
    ZeroGap.shift_four_two
    ZeroGap.fits423 ZeroGap.sizes423 ZeroGap.gram423 ?_
  change ((∑ a : Fin 16, ZeroGap.rowSum 4 2 3 a.val) : ℂ) / _ = _
  simp only [ZeroGap.rows423_check]
  rw [← map_sum GaussianInt.toComplex, ZeroGap.rows423_total, map_ofNat GaussianInt.toComplex]
  norm_num [show Nat.choose 6 4 = 15 by decide]

theorem ZeroGap.fits426 (j : Fin 6) :
    ∀ p ∈ ZeroGap.support 4 6 j.val, p.1 < 16 := by
  fin_cases j <;> simp [ZeroGap.support]

theorem ZeroGap.sizes426 (j : Fin 6) :
    ZeroGap.size 4 6 j = 1 ∨ ZeroGap.size 4 6 j = 2 := by
  fin_cases j <;> decide

theorem ZeroGap.gram426 (i j : Fin 6) :
    ZeroGap.gram 4 2 6 i j =
      if i = j then (ZeroGap.size 4 6 i : GaussianInt) else 0 := by
  fin_cases i <;> fin_cases j <;> decide

theorem ZeroGap.score426 : ZeroGap.closure 4 2 6 (8 / 21) := by
  refine ZeroGap.certify 4 2 6 _ (by decide) (by decide) ZeroGap.decode_bij_42
    ZeroGap.shift_four_two
    ZeroGap.fits426 ZeroGap.sizes426 ZeroGap.gram426 ?_
  change ((∑ a : Fin 16, ZeroGap.rowSum 4 2 6 a.val) : ℂ) / _ = _
  simp only [ZeroGap.rows426_check]
  rw [← map_sum GaussianInt.toComplex, ZeroGap.rows426_total, map_ofNat GaussianInt.toComplex]
  norm_num [show Nat.choose 9 4 = 126 by decide]

theorem wishpool_solution : wishpool_target_prop := by
  intro d n h
  have hs : ZeroGap.closure d n 3 (3 / 5) ∧ ZeroGap.closure d n 6 (8 / 21) := by
    rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ZeroGap.score233, ZeroGap.score236⟩
    · exact ⟨ZeroGap.score243, ZeroGap.score246⟩
    · exact ⟨ZeroGap.score423, ZeroGap.score426⟩
  constructor
  · have h3 := hs.1
    unfold ZeroGap.closure at h3
    simp only [ZeroGap.contraction_as_target] at h3
    exact h3
  · have h6 := hs.2
    unfold ZeroGap.closure at h6
    simp only [ZeroGap.contraction_as_target] at h6
    exact h6
