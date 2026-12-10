-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Combinatorics.ExtremalDensity.NagyOptimizerMonotonicity

open D5.S3.Combinatorics.ExtremalDensity

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  first
  | change ¬ NagyOptimizerMonotonicity.claim
    exact NagyOptimizerMonotonicity.result
  | have sameClass (beta q : ℝ) (n : ℕ) (i : Fin n) :
        DaySarkarTOptimizer.vertexClass beta q n i =
          ThreeClassHomomorphismLimit.vertexClass beta q n i := by
      unfold DaySarkarTOptimizer.vertexClass ThreeClassHomomorphismLimit.vertexClass
      simp only [DaySarkarTOptimizer.yW, DaySarkarTOptimizer.rW,
        ThreeClassHomomorphismLimit.yW, ThreeClassHomomorphismLimit.rW] <;> split_ifs <;> rfl
    have sameGraph (beta q : ℝ) (n : ℕ) :
        DaySarkarTOptimizer.tGraph beta q n = ThreeClassHomomorphismLimit.tGraph beta q n := by
      ext i j
      change (i ≠ j ∧ DaySarkarTOptimizer.classAllowed
          (DaySarkarTOptimizer.vertexClass beta q n i) (DaySarkarTOptimizer.vertexClass beta q n j)) ↔
        (i ≠ j ∧ ThreeClassHomomorphismLimit.classAllowed
          (ThreeClassHomomorphismLimit.vertexClass beta q n i)
          (ThreeClassHomomorphismLimit.vertexClass beta q n j))
      simp only [sameClass, DaySarkarTOptimizer.classAllowed, ThreeClassHomomorphismLimit.classAllowed]
    have sameDensity {v : ℕ} (G : SimpleGraph (Fin v)) (beta : ℝ) :
        DaySarkarTOptimizer.tDens G beta = ThreeClassHomomorphismLimit.tDens G beta := by
      funext q
      simp only [DaySarkarTOptimizer.tDens, ThreeClassHomomorphismLimit.tDens, sameGraph,
        DaySarkarTOptimizer.homCount, ThreeClassHomomorphismLimit.homCount]
    simpa only [wishpool_target_prop, NagyOptimizerMonotonicity.claim, sameDensity]
      using NagyOptimizerMonotonicity.result
