import Mathlib

open Filter

/-- Limiting shares of the yellow, red and blue parts. -/
noncomputable def DaySarkarTOptimizer.yW (beta q : ℝ) : ℝ := Real.sqrt beta * q
noncomputable def DaySarkarTOptimizer.rW (beta q : ℝ) : ℝ := 1 - Real.sqrt (1 - beta * (1 - q ^ 2))
noncomputable def DaySarkarTOptimizer.bW (beta q : ℝ) : ℝ :=
  Real.sqrt (1 - beta * (1 - q ^ 2)) - Real.sqrt beta * q

/-- The yellow and red part sizes use natural floors. The blue part is the remainder. -/
noncomputable def DaySarkarTOptimizer.vertexClass (beta q : ℝ) (n : ℕ) (i : Fin n) : Fin 3 :=
  if i.val < ⌊DaySarkarTOptimizer.yW beta q * n⌋₊ then 1
  else if i.val < ⌊DaySarkarTOptimizer.yW beta q * n⌋₊ + ⌊DaySarkarTOptimizer.rW beta q * n⌋₊ then 0 else 2

/-- Allowed colour pairs, with red, yellow and blue coded by 0, 1 and 2. -/
noncomputable def DaySarkarTOptimizer.classAllowed (a b : Fin 3) : Prop :=
  (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 0) ∨ a = 0 ∨ b = 0

/-- The loopless three-part graph of Day and Sarkar, §2, p. 4. -/
noncomputable def DaySarkarTOptimizer.tGraph (beta q : ℝ) (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ DaySarkarTOptimizer.classAllowed (DaySarkarTOptimizer.vertexClass beta q n i) (DaySarkarTOptimizer.vertexClass beta q n j)
  symm := ⟨by
    intro i j h
    rcases h with ⟨hne,h⟩
    refine ⟨hne.symm, ?_⟩
    rcases h with h | h | h | h
    · exact Or.inl ⟨h.2,h.1⟩
    · exact Or.inr (Or.inl ⟨h.2,h.1⟩)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))⟩
  loopless := ⟨by intro i h; exact h.1 rfl⟩

/-- The number of edge-preserving maps, including noninjective maps. -/
noncomputable def DaySarkarTOptimizer.homCount {v n : ℕ} (G : SimpleGraph (Fin v)) (H : SimpleGraph (Fin n)) : ℕ :=
  Nat.card {f : Fin v → Fin n // ∀ i j, G.Adj i j → H.Adj (f i) (f j)}

/-- The limiting homomorphism density from Day and Sarkar, §2, p. 3. -/
noncomputable def DaySarkarTOptimizer.tDens {v : ℕ} (G : SimpleGraph (Fin v)) (beta q : ℝ) : ℝ :=
  limUnder Filter.atTop (fun n : ℕ => (DaySarkarTOptimizer.homCount G (DaySarkarTOptimizer.tGraph beta q n) : ℝ) / (n : ℝ)^v)

/-- Day–Sarkar Conjecture 2: a nondecreasing selection of maximisers. -/
def wishpool_target_prop : Prop := ∀ (v : ℕ) (G : SimpleGraph (Fin v)), ∃ qf : ℝ → ℝ,
  (∀ beta ∈ Set.Icc (0 : ℝ) 1, qf beta ∈ Set.Icc (0 : ℝ) 1 ∧
    IsMaxOn (DaySarkarTOptimizer.tDens G beta) (Set.Icc 0 1) (qf beta)) ∧
  MonotoneOn qf (Set.Icc 0 1)
