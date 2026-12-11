import Mathlib

def wishpool_target_prop : Prop :=
  let Config (n k : ℕ) := {s : Finset (Fin n) // s.card = k}
  let gateMatrix (n k : ℕ) (edge : Fin n × Fin n) :
      Matrix (Config n k) (Config n k) ℂ :=
    fun s t =>
      (if s = t then 1 / 2 else 0) +
        (if s.val = t.val.map (Equiv.swap edge.1 edge.2).toEmbedding then 1 / 2 else 0)
  let patternMatrix (n k : ℕ) (gates : List (Fin n × Fin n)) :
      Matrix (Config n k) (Config n k) ℂ :=
    (gates.map (gateMatrix n k)).reverse.prod
  let gap (n k : ℕ) (gates : List (Fin n × Fin n)) : ℝ :=
    1 - sSup {r : ℝ | ∃ (μ : ℂ) (v : Config n k → ℂ),
      v ≠ 0 ∧ Finset.sum Finset.univ v = 0 ∧
        Matrix.mulVec (patternMatrix n k gates) v = μ • v ∧ r = ‖μ‖}
  ∀ (c a : ℕ) (family : (n : ℕ) → List (Fin n × Fin n)),
    (∀ n, 2 ≤ n →
      (∀ edge ∈ family n, edge.1 ≠ edge.2) ∧
        (SimpleGraph.fromRel (fun i j => (i, j) ∈ family n)).Connected ∧
        (family n).length ≤ c * n ^ a) →
    ((∀ n k l : ℕ, 2 ≤ n → 1 ≤ k → k < n → 1 ≤ l → l < n →
      gap n k (family n) = gap n l (family n)) ∨
    (∀ k l : ℕ, 1 ≤ k → 1 ≤ l →
      ∃ C decay : ℝ, 0 < C ∧ 0 < decay ∧ ∃ N : ℕ,
        ∀ n : ℕ, N ≤ n → 2 ≤ n → k < n → l < n →
          |gap n k (family n) - gap n l (family n)| ≤ C * Real.exp (-(decay * (n : ℝ)))))
