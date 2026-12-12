import Mathlib

def wishpool_target_prop : Prop := by
  classical
  exact
    let hasZeroGap := fun (d n s : ℕ) (intrinsicScore : ℂ) =>
      let root : ℂ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (d : ℂ))
      let weyl (a b : Fin n → Fin d) : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ :=
        Matrix.of (fun x y =>
          (Finset.univ : Finset (Fin n)).prod (fun j =>
            if ((y j).val + (a j).val) % d = (x j).val then
              root ^ ((b j).val * (y j).val)
            else 0))
      let moment := fun (A : Matrix (Fin s) (Fin s) ℂ) =>
        ((Finset.univ : Finset (Equiv.Perm (Fin 4))).sum (fun σ =>
          (Finset.univ : Finset (Fin 4 → Fin s)).sum (fun x =>
            (Finset.univ : Finset (Fin 4)).prod (fun j =>
              if j.val % 2 = 0 then
                A (x j) (x (σ j))
              else
                star (A (x (σ j)) (x j)))))) /
          (24 * (Nat.choose (s + 3) 4 : ℂ))
      ∃ V : Matrix (Fin n → Fin d) (Fin s) ℂ,
        Matrix.conjTranspose V * V = 1 ∧
          ((Finset.univ : Finset ((Fin n → Fin d) × (Fin n → Fin d))).sum
            (fun ab => moment (Matrix.conjTranspose V * weyl ab.1 ab.2 * V))) /
            (d : ℂ) ^ n = intrinsicScore
    ∀ d n : ℕ, (d = 2 ∧ (n = 3 ∨ n = 4)) ∨ (d = 4 ∧ n = 2) →
      hasZeroGap d n 3 (3 / 5) ∧ hasZeroGap d n 6 (8 / 21)
