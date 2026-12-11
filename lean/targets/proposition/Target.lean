import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n q : ℕ), 2 ≤ n → 3 ≤ q → Odd q →
    let score (σ : Equiv.Perm (Fin n)) : ℤ :=
      Finset.univ.sum (fun i : Fin n => ((i.val : ℤ) - ((σ i).val : ℤ)) ^ q)
    ∃ (s : ℕ) (τ : Equiv.Perm (Fin n)),
      1 ≤ s ∧ s ≤ n / 2 ∧
      (∀ i : Fin n, (τ i).val =
        (if i.val < n - s then i.val + s else n - 1 - i.val)) ∧
      (∀ σ : Equiv.Perm (Fin n), abs (score σ) ≤ abs (score τ))
