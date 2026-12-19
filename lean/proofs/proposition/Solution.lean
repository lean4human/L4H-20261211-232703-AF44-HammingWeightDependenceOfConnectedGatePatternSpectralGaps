import Mathlib
import Target

private abbrev AF44.Config (n k : ℕ) := {s : Finset (Fin n) // s.card = k}

private def AF44.swapCfg {n k : ℕ} (a b : Fin n) (s : AF44.Config n k) : AF44.Config n k :=
  ⟨s.val.map (Equiv.swap a b).toEmbedding, by simp [s.property]⟩

private noncomputable def AF44.gateMat (n k : ℕ) (edge : Fin n × Fin n) :
    Matrix (AF44.Config n k) (AF44.Config n k) ℂ :=
  fun s t =>
    (if s = t then (1 / 2 : ℂ) else 0) +
      (if s.val = t.val.map (Equiv.swap edge.1 edge.2).toEmbedding then (1 / 2 : ℂ) else 0)

private noncomputable def AF44.patMat (n k : ℕ) (gates : List (Fin n × Fin n)) :
    Matrix (AF44.Config n k) (AF44.Config n k) ℂ :=
  (gates.map (AF44.gateMat n k)).reverse.prod

private lemma AF44.gateMat_mulVec {n k : ℕ} (edge : Fin n × Fin n)
    (v : AF44.Config n k → ℂ) (s : AF44.Config n k) :
    Matrix.mulVec (AF44.gateMat n k edge) v s =
      (1 / 2 : ℂ) * v s + (1 / 2 : ℂ) * v (AF44.swapCfg edge.1 edge.2 s) := by
  simp only [Matrix.mulVec, dotProduct, AF44.gateMat, add_mul, Finset.sum_add_distrib]
  have h1 : (Finset.univ.sum fun t : AF44.Config n k => (if s = t then (1 / 2 : ℂ) else 0) * v t) =
      (1 / 2 : ℂ) * v s := by
    simp
  have h2 : (Finset.univ.sum fun t : AF44.Config n k =>
      (if s.val = t.val.map (Equiv.swap edge.1 edge.2).toEmbedding then (1 / 2 : ℂ) else 0) * v t) =
      (1 / 2 : ℂ) * v (AF44.swapCfg edge.1 edge.2 s) := by
    have hiff : ∀ t : AF44.Config n k,
        (s.val = t.val.map (Equiv.swap edge.1 edge.2).toEmbedding) ↔
          t = AF44.swapCfg edge.1 edge.2 s := by
      intro t
      constructor
      · intro h
        apply Subtype.ext
        change t.val = s.val.map (Equiv.swap edge.1 edge.2).toEmbedding
        rw [h]
        ext x
        simp
      · intro h
        rw [h]
        change s.val = (s.val.map (Equiv.swap edge.1 edge.2).toEmbedding).map (Equiv.swap edge.1 edge.2).toEmbedding
        ext x
        simp
    simp_rw [hiff]
    simp
  rw [h1, h2]

private lemma AF44.patMat_nil (n k : ℕ) : AF44.patMat n k [] = 1 := by
  simp [AF44.patMat]

private lemma AF44.patMat_cons (n k : ℕ) (e : Fin n × Fin n) (es : List (Fin n × Fin n)) :
    AF44.patMat n k (e :: es) = AF44.patMat n k es * AF44.gateMat n k e := by
  simp [AF44.patMat]

private lemma AF44.patMat_append (n k : ℕ) (l₁ l₂ : List (Fin n × Fin n)) :
    AF44.patMat n k (l₁ ++ l₂) = AF44.patMat n k l₂ * AF44.patMat n k l₁ := by
  simp [AF44.patMat]

private lemma AF44.patMat_mulVec_append {n k : ℕ} (l₁ l₂ : List (Fin n × Fin n))
    (v : AF44.Config n k → ℂ) :
    Matrix.mulVec (AF44.patMat n k (l₁ ++ l₂)) v =
      Matrix.mulVec (AF44.patMat n k l₂) (Matrix.mulVec (AF44.patMat n k l₁) v) := by
  rw [AF44.patMat_append, ← Matrix.mulVec_mulVec]

private lemma AF44.gateMat_norm_le {n k : ℕ} (e : Fin n × Fin n)
    (v : AF44.Config n k → ℂ) (M : ℝ) (hM : ∀ s, ‖v s‖ ≤ M) (s : AF44.Config n k) :
    ‖Matrix.mulVec (AF44.gateMat n k e) v s‖ ≤ M := by
  rw [AF44.gateMat_mulVec]
  calc ‖(1 / 2 : ℂ) * v s + (1 / 2 : ℂ) * v (AF44.swapCfg e.1 e.2 s)‖
      ≤ ‖(1 / 2 : ℂ) * v s‖ + ‖(1 / 2 : ℂ) * v (AF44.swapCfg e.1 e.2 s)‖ := norm_add_le _ _
    _ = (1 / 2 : ℝ) * ‖v s‖ + (1 / 2 : ℝ) * ‖v (AF44.swapCfg e.1 e.2 s)‖ := by simp
    _ ≤ (1 / 2 : ℝ) * M + (1 / 2 : ℝ) * M := by
        have h1 := hM s
        have h2 := hM (AF44.swapCfg e.1 e.2 s)
        linarith
    _ = M := by ring

private lemma AF44.patMat_norm_le {n k : ℕ} (gates : List (Fin n × Fin n))
    (v : AF44.Config n k → ℂ) (M : ℝ) (hM : ∀ s, ‖v s‖ ≤ M) :
    ∀ s, ‖Matrix.mulVec (AF44.patMat n k gates) v s‖ ≤ M := by
  induction gates generalizing v with
  | nil =>
    intro s
    rw [AF44.patMat_nil, Matrix.one_mulVec]
    exact hM s
  | cons e es ih =>
    rw [AF44.patMat_cons, ← Matrix.mulVec_mulVec]
    exact ih (Matrix.mulVec (AF44.gateMat n k e) v) (AF44.gateMat_norm_le e v M hM)

private lemma AF44.eig_norm_le_one {n k : ℕ} (gates : List (Fin n × Fin n))
    (μ : ℂ) (v : AF44.Config n k → ℂ) (hv : v ≠ 0)
    (heig : Matrix.mulVec (AF44.patMat n k gates) v = μ • v) :
    ‖μ‖ ≤ 1 := by
  have hex : ∃ s₀, v s₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  have hne : (Finset.univ : Finset (AF44.Config n k)).Nonempty := by
    rcases hex with ⟨s₀, _⟩
    exact ⟨s₀, Finset.mem_univ s₀⟩
  obtain ⟨smax, _, hsmax⟩ := Finset.exists_max_image Finset.univ (fun s => ‖v s‖) hne
  have hpos : 0 < ‖v smax‖ := by
    rcases hex with ⟨s₀, hs₀⟩
    exact lt_of_lt_of_le (norm_pos_iff.mpr hs₀) (hsmax s₀ (Finset.mem_univ s₀))
  have hle := AF44.patMat_norm_le gates v ‖v smax‖ (fun s => hsmax s (Finset.mem_univ s)) smax
  rw [heig, Pi.smul_apply, smul_eq_mul, norm_mul] at hle
  nlinarith

private lemma AF44.patMat_mulVec_invariant {n k : ℕ} (gates : List (Fin n × Fin n))
    (v : AF44.Config n k → ℂ)
    (hinv : ∀ e ∈ gates, ∀ s, v (AF44.swapCfg e.1 e.2 s) = v s) :
    Matrix.mulVec (AF44.patMat n k gates) v = v := by
  induction gates with
  | nil =>
    rw [AF44.patMat_nil, Matrix.one_mulVec]
  | cons e es ih =>
    rw [AF44.patMat_cons, ← Matrix.mulVec_mulVec]
    have he : Matrix.mulVec (AF44.gateMat n k e) v = v := by
      funext s
      rw [AF44.gateMat_mulVec, hinv e List.mem_cons_self s]
      ring
    rw [he]
    exact ih (fun e' he' => hinv e' (List.mem_cons_of_mem e he'))

private lemma AF44.patMat_mulVec_const_on {n k : ℕ} (gates : List (Fin n × Fin n))
    (P : AF44.Config n k → Prop) (c : ℂ) (v : AF44.Config n k → ℂ)
    (hP : ∀ e ∈ gates, ∀ s, P s → P (AF44.swapCfg e.1 e.2 s))
    (hv : ∀ s, P s → v s = c) :
    ∀ s, P s → Matrix.mulVec (AF44.patMat n k gates) v s = c := by
  induction gates generalizing v with
  | nil =>
    intro s hs
    rw [AF44.patMat_nil, Matrix.one_mulVec]
    exact hv s hs
  | cons e es ih =>
    rw [AF44.patMat_cons, ← Matrix.mulVec_mulVec]
    refine ih (Matrix.mulVec (AF44.gateMat n k e) v)
      (fun e' he' => hP e' (List.mem_cons_of_mem e he')) ?_
    intro s hs
    rw [AF44.gateMat_mulVec, hv s hs, hv _ (hP e List.mem_cons_self s hs)]
    ring

private lemma AF44.half_lt {m : ℕ} (x : Fin (2 ^ (m + 1))) : x.val / 2 < 2 ^ m := by
  have hx := x.isLt
  have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
  omega

private def AF44.evenIdx {m : ℕ} (j : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
  ⟨2 * j.val, by rw [pow_succ]; omega⟩

private def AF44.oddIdx {m : ℕ} (j : Fin (2 ^ m)) : Fin (2 ^ (m + 1)) :=
  ⟨2 * j.val + 1, by rw [pow_succ]; omega⟩

private lemma AF44.evenIdx_injective {m : ℕ} : Function.Injective (@AF44.evenIdx m) := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [AF44.evenIdx] at this
  omega

private lemma AF44.oddIdx_injective {m : ℕ} : Function.Injective (@AF44.oddIdx m) := by
  intro a b h
  apply Fin.ext
  have := congrArg Fin.val h
  simp only [AF44.oddIdx] at this
  omega

private lemma AF44.evenIdx_ne_oddIdx {m : ℕ} (a b : Fin (2 ^ m)) :
    AF44.evenIdx a ≠ AF44.oddIdx b := by
  intro h
  have := congrArg Fin.val h
  simp only [AF44.evenIdx, AF44.oddIdx] at this
  omega

private def AF44.pairLayer (m : ℕ) : List (Fin (2 ^ (m + 1)) × Fin (2 ^ (m + 1))) :=
  (List.finRange (2 ^ m)).map fun j => (AF44.evenIdx j, AF44.oddIdx j)

private def AF44.bfGates : (m : ℕ) → List (Fin (2 ^ m) × Fin (2 ^ m))
  | 0 => []
  | m + 1 =>
    AF44.pairLayer m ++
      (AF44.bfGates m).map (fun e => (AF44.evenIdx e.1, AF44.evenIdx e.2)) ++
      (AF44.bfGates m).map (fun e => (AF44.oddIdx e.1, AF44.oddIdx e.2))

private lemma AF44.bfGates_length_le (m : ℕ) : (AF44.bfGates m).length ≤ (2 ^ m) ^ 2 := by
  have hlen : ∀ k : ℕ, (AF44.bfGates k).length ≤ k * 2 ^ k := by
    intro k
    induction k with
    | zero => simp [AF44.bfGates]
    | succ k ih =>
      simp only [AF44.bfGates, AF44.pairLayer, List.length_append, List.length_map, List.length_finRange]
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
      rw [h2]
      have h3 : (k + 1) * (2 * 2 ^ k) = 2 ^ k + 2 ^ k + k * 2 ^ k + k * 2 ^ k := by ring
      omega
  have h1 : m ≤ 2 ^ m := Nat.le_of_lt Nat.lt_two_pow_self
  calc (AF44.bfGates m).length ≤ m * 2 ^ m := hlen m
    _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ h1
    _ = (2 ^ m) ^ 2 := by ring

private lemma AF44.bfGates_ne (m : ℕ) : ∀ e ∈ AF44.bfGates m, e.1 ≠ e.2 := by
  induction m with
  | zero => simp [AF44.bfGates]
  | succ m ih =>
    intro e he
    simp only [AF44.bfGates, AF44.pairLayer, List.mem_append, List.mem_map] at he
    rcases he with (⟨j, _, rfl⟩ | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩
    · exact AF44.evenIdx_ne_oddIdx j j
    · intro h; exact ih e' he' (AF44.evenIdx_injective h)
    · intro h; exact ih e' he' (AF44.oddIdx_injective h)

private lemma AF44.bfGates_connected (m : ℕ) :
    (SimpleGraph.fromRel (fun i j : Fin (2 ^ m) => (i, j) ∈ AF44.bfGates m)).Connected := by
  induction m with
  | zero =>
    have : Nonempty (Fin (2 ^ 0)) := ⟨⟨0, by norm_num⟩⟩
    refine ⟨fun u v => ?_⟩
    have h : u = v := Fin.ext (by omega)
    rw [h]
  | succ m ih =>
    have : Nonempty (Fin (2 ^ (m + 1))) := ⟨⟨0, by positivity⟩⟩
    let G := SimpleGraph.fromRel (fun i j : Fin (2 ^ (m + 1)) => (i, j) ∈ AF44.bfGates (m + 1))
    have hreach_even : ∀ a b : Fin (2 ^ m), G.Reachable (AF44.evenIdx a) (AF44.evenIdx b) := by
      intro a b
      obtain ⟨p⟩ := ih.preconnected a b
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | @cons u v w huv _ ihp =>
        refine SimpleGraph.Reachable.trans ?_ ihp
        apply SimpleGraph.Adj.reachable
        simp only [G, SimpleGraph.fromRel_adj]
        refine ⟨fun h => huv.ne (AF44.evenIdx_injective h), ?_⟩
        simp only [SimpleGraph.fromRel_adj] at huv
        rcases huv.2 with h1 | h2
        · left
          simp only [AF44.bfGates, List.mem_append, List.mem_map]
          left; right; exact ⟨(u, v), h1, rfl⟩
        · right
          simp only [AF44.bfGates, List.mem_append, List.mem_map]
          left; right; exact ⟨(v, u), h2, rfl⟩
    have hreach_pair : ∀ j : Fin (2 ^ m), G.Reachable (AF44.evenIdx j) (AF44.oddIdx j) := by
      intro j
      apply SimpleGraph.Adj.reachable
      simp only [G, SimpleGraph.fromRel_adj]
      refine ⟨AF44.evenIdx_ne_oddIdx j j, Or.inl ?_⟩
      simp only [AF44.bfGates, AF44.pairLayer, List.mem_append, List.mem_map]
      left; left; exact ⟨j, List.mem_finRange j, rfl⟩
    have hto0 : ∀ x : Fin (2 ^ (m + 1)), G.Reachable x ⟨0, by positivity⟩ := by
      intro x
      let j : Fin (2 ^ m) := ⟨x.val / 2, AF44.half_lt x⟩
      have h0 : (⟨0, by positivity⟩ : Fin (2 ^ (m + 1))) = AF44.evenIdx ⟨0, by positivity⟩ := by
        apply Fin.ext; simp [AF44.evenIdx]
      rw [h0]
      by_cases hp : x.val % 2 = 0
      · have hxe : x = AF44.evenIdx j := by apply Fin.ext; simp [AF44.evenIdx, j]; omega
        rw [hxe]
        exact hreach_even j ⟨0, by positivity⟩
      · have hxo : x = AF44.oddIdx j := by apply Fin.ext; simp [AF44.oddIdx, j]; omega
        rw [hxo]
        exact (hreach_pair j).symm.trans (hreach_even j ⟨0, by positivity⟩)
    exact ⟨fun u v => (hto0 u).trans (hto0 v).symm⟩

private def AF44.starGates (n : ℕ) (hn : 2 ≤ n) : List (Fin n × Fin n) :=
  List.ofFn fun i : Fin (n - 1) =>
    (⟨0, by omega⟩, ⟨i.val + 1, by omega⟩)

private lemma AF44.starGates_length_le (n : ℕ) (hn : 2 ≤ n) :
    (AF44.starGates n hn).length ≤ n ^ 2 := by
  simp only [AF44.starGates, List.length_ofFn]
  calc n - 1 ≤ n := Nat.sub_le n 1
    _ ≤ n * n := Nat.le_mul_self n
    _ = n ^ 2 := (sq n).symm

private lemma AF44.starGates_ne (n : ℕ) (hn : 2 ≤ n) :
    ∀ e ∈ AF44.starGates n hn, e.1 ≠ e.2 := by
  intro e he
  simp only [AF44.starGates, List.mem_ofFn] at he
  rcases he with ⟨i, rfl⟩
  intro h
  have := congrArg Fin.val h
  simp at this

private lemma AF44.starGates_connected (n : ℕ) (hn : 2 ≤ n) :
    (SimpleGraph.fromRel (fun i j : Fin n => (i, j) ∈ AF44.starGates n hn)).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let G := SimpleGraph.fromRel (fun i j : Fin n => (i, j) ∈ AF44.starGates n hn)
  have hto0 : ∀ x : Fin n, G.Reachable x ⟨0, by omega⟩ := by
    intro x
    by_cases hx : x.val = 0
    · have : x = ⟨0, by omega⟩ := Fin.ext hx
      rw [this]
    · apply SimpleGraph.Adj.reachable
      simp only [G, SimpleGraph.fromRel_adj]
      refine ⟨fun h => hx (congrArg Fin.val h), Or.inr ?_⟩
      simp only [AF44.starGates, List.mem_ofFn]
      refine ⟨⟨x.val - 1, by omega⟩, ?_⟩
      ext
      · simp
      · simp; omega
  exact ⟨fun u v => (hto0 u).trans (hto0 v).symm⟩

private def AF44.sing {n : ℕ} (x : Fin n) : AF44.Config n 1 :=
  ⟨{x}, Finset.card_singleton x⟩

private lemma AF44.sing_bijective (n : ℕ) : Function.Bijective (@AF44.sing n) := by
  constructor
  · intro x y h
    have hv : ({x} : Finset (Fin n)) = {y} := congrArg Subtype.val h
    exact Finset.singleton_injective hv
  · intro s
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp s.property
    exact ⟨x, Subtype.ext hx.symm⟩

private lemma AF44.swapCfg_sing {n : ℕ} (a b x : Fin n) :
    AF44.swapCfg a b (AF44.sing x) = AF44.sing (Equiv.swap a b x) := by
  apply Subtype.ext
  simp [AF44.swapCfg, AF44.sing]

private lemma AF44.patMat_map_sing {n₁ n₂ : ℕ} (f : Fin n₁ → Fin n₂) (hf : Function.Injective f)
    (gates : List (Fin n₁ × Fin n₁)) (v : AF44.Config n₂ 1 → ℂ) :
    (∀ j : Fin n₁,
      Matrix.mulVec (AF44.patMat n₂ 1 (gates.map fun e => (f e.1, f e.2))) v (AF44.sing (f j)) =
      Matrix.mulVec (AF44.patMat n₁ 1 gates) (fun s => v ⟨s.val.map ⟨f, hf⟩, by simp [s.property]⟩) (AF44.sing j)) ∧
    (∀ y : Fin n₂, (∀ j : Fin n₁, f j ≠ y) →
      Matrix.mulVec (AF44.patMat n₂ 1 (gates.map fun e => (f e.1, f e.2))) v (AF44.sing y) = v (AF44.sing y)) := by
  induction gates generalizing v with
  | nil =>
    constructor
    · intro j; simp [AF44.patMat_nil, AF44.sing]
    · intro y _; simp [AF44.patMat_nil]
  | cons e es ih =>
    simp only [List.map_cons, AF44.patMat_cons, ← Matrix.mulVec_mulVec]
    let v' := Matrix.mulVec (AF44.gateMat n₂ 1 (f e.1, f e.2)) v
    have hstep1 : ∀ j : Fin n₁,
        v' (AF44.sing (f j)) =
        Matrix.mulVec (AF44.gateMat n₁ 1 e) (fun s => v ⟨s.val.map ⟨f, hf⟩, by simp [s.property]⟩) (AF44.sing j) := by
      intro j
      simp only [v', AF44.gateMat_mulVec, AF44.swapCfg_sing]
      have hsw : Equiv.swap (f e.1) (f e.2) (f j) = f (Equiv.swap e.1 e.2 j) := by
        by_cases h1 : j = e.1
        · subst h1; simp
        · by_cases h2 : j = e.2
          · subst h2; simp
          · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (hf h)) (fun h => h2 (hf h)),
                Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hsw]
      have hmap : ∀ x : Fin n₁, (⟨(AF44.sing x).val.map ⟨f, hf⟩, by simp [(AF44.sing x).property]⟩ : AF44.Config n₂ 1) =
          AF44.sing (f x) := fun x => by apply Subtype.ext; simp [AF44.sing]
      rw [hmap j, hmap (Equiv.swap e.1 e.2 j)]
    have hstep2 : ∀ y : Fin n₂, (∀ j : Fin n₁, f j ≠ y) → v' (AF44.sing y) = v (AF44.sing y) := by
      intro y hy
      simp only [v', AF44.gateMat_mulVec, AF44.swapCfg_sing]
      rw [Equiv.swap_apply_of_ne_of_ne (Ne.symm (hy e.1)) (Ne.symm (hy e.2))]
      ring
    obtain ⟨ih1, ih2⟩ := ih v'
    constructor
    · intro j
      rw [ih1 j]
      have hfun : (fun s : AF44.Config n₁ 1 => v' ⟨s.val.map ⟨f, hf⟩, by simp [s.property]⟩) =
          Matrix.mulVec (AF44.gateMat n₁ 1 e) (fun s => v ⟨s.val.map ⟨f, hf⟩, by simp [s.property]⟩) := by
        funext s
        obtain ⟨x, rfl⟩ := (AF44.sing_bijective n₁).2 s
        have hmap : (⟨(AF44.sing x).val.map ⟨f, hf⟩, by simp [(AF44.sing x).property]⟩ : AF44.Config n₂ 1) =
            AF44.sing (f x) := by apply Subtype.ext; simp [AF44.sing]
        rw [hmap]
        exact hstep1 x
      rw [hfun]
    · intro y hy
      rw [ih2 y hy, hstep2 y hy]

private lemma AF44.pairLayer_k1_aux (m : ℕ) (l : List (Fin (2 ^ m))) (hl : l.Nodup)
    (v : AF44.Config (2 ^ (m + 1)) 1 → ℂ) (x : Fin (2 ^ (m + 1))) :
    Matrix.mulVec (AF44.patMat (2 ^ (m + 1)) 1 (l.map fun j => (AF44.evenIdx j, AF44.oddIdx j))) v (AF44.sing x) =
      if ⟨x.val / 2, AF44.half_lt x⟩ ∈ l then
        (1 / 2 : ℂ) * (v (AF44.sing (AF44.evenIdx ⟨x.val / 2, AF44.half_lt x⟩)) +
          v (AF44.sing (AF44.oddIdx ⟨x.val / 2, AF44.half_lt x⟩)))
      else v (AF44.sing x) := by
  induction l generalizing v with
  | nil => simp [AF44.patMat_nil]
  | cons j ls ih =>
    rcases List.nodup_cons.mp hl with ⟨hj, hls⟩
    simp only [List.map_cons, AF44.patMat_cons, ← Matrix.mulVec_mulVec]
    let v' := Matrix.mulVec (AF44.gateMat (2 ^ (m + 1)) 1 (AF44.evenIdx j, AF44.oddIdx j)) v
    set q : Fin (2 ^ m) := ⟨x.val / 2, AF44.half_lt x⟩
    rw [ih hls v']
    have hv'_at : ∀ y : Fin (2 ^ (m + 1)),
        v' (AF44.sing y) =
          if y = AF44.evenIdx j ∨ y = AF44.oddIdx j then
            (1 / 2 : ℂ) * (v (AF44.sing (AF44.evenIdx j)) + v (AF44.sing (AF44.oddIdx j)))
          else v (AF44.sing y) := by
      intro y
      simp only [v', AF44.gateMat_mulVec, AF44.swapCfg_sing]
      by_cases h1 : y = AF44.evenIdx j
      · subst h1; simp; ring
      · by_cases h2 : y = AF44.oddIdx j
        · subst h2; simp; ring
        · simp [h1, h2, Equiv.swap_apply_of_ne_of_ne h1 h2]; ring
    by_cases hq_in : q ∈ ls
    · have hq_ne : q ≠ j := fun h => hj (h ▸ hq_in)
      have h1 : AF44.evenIdx q ≠ AF44.evenIdx j ∧ AF44.evenIdx q ≠ AF44.oddIdx j :=
        ⟨fun h => hq_ne (AF44.evenIdx_injective h), AF44.evenIdx_ne_oddIdx q j⟩
      have h2 : AF44.oddIdx q ≠ AF44.evenIdx j ∧ AF44.oddIdx q ≠ AF44.oddIdx j :=
        ⟨(AF44.evenIdx_ne_oddIdx j q).symm, fun h => hq_ne (AF44.oddIdx_injective h)⟩
      simp only [hq_in, List.mem_cons, or_true, ↓reduceIte]
      rw [hv'_at (AF44.evenIdx q), hv'_at (AF44.oddIdx q)]
      simp [h1, h2]
    · simp only [hq_in, ↓reduceIte, List.mem_cons, or_false]
      rw [hv'_at x]
      have hiff : (x = AF44.evenIdx j ∨ x = AF44.oddIdx j) ↔ q = j := by
        constructor
        · rintro (rfl | rfl) <;> apply Fin.ext <;> simp [q, AF44.evenIdx, AF44.oddIdx] <;> try omega
        · intro h
          have hval : x.val / 2 = j.val := congrArg Fin.val h
          by_cases hp : x.val % 2 = 0
          · left; apply Fin.ext; simp [AF44.evenIdx]; omega
          · right; apply Fin.ext; simp [AF44.oddIdx]; omega
      by_cases hqj : q = j
      · simp only [hqj, hiff.mpr hqj, ↓reduceIte]
      · simp only [hqj, mt hiff.mp hqj, ↓reduceIte]

private lemma AF44.bfGates_k1 (m : ℕ) :
    ∀ (v : AF44.Config (2 ^ m) 1 → ℂ) (s : AF44.Config (2 ^ m) 1),
    Matrix.mulVec (AF44.patMat (2 ^ m) 1 (AF44.bfGates m)) v s =
      (1 / (2 ^ m : ℂ)) * Finset.univ.sum v := by
  induction m with
  | zero =>
    intro v s
    rw [AF44.bfGates, AF44.patMat_nil, Matrix.one_mulVec]
    have huniv : (Finset.univ : Finset (AF44.Config (2 ^ 0) 1)) = {s} := by
      ext t
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      obtain ⟨x, rfl⟩ := (AF44.sing_bijective (2 ^ 0)).2 t
      obtain ⟨y, rfl⟩ := (AF44.sing_bijective (2 ^ 0)).2 s
      congr 1; apply Fin.ext; omega
    rw [huniv, Finset.sum_singleton]
    simp
  | succ m ih =>
    intro v s
    obtain ⟨x, rfl⟩ := (AF44.sing_bijective (2 ^ (m + 1))).2 s
    simp only [AF44.bfGates, AF44.patMat_mulVec_append]
    set w := Matrix.mulVec (AF44.patMat (2 ^ (m + 1)) 1 (AF44.pairLayer m)) v
    set w₁ := Matrix.mulVec (AF44.patMat (2 ^ (m + 1)) 1
      ((AF44.bfGates m).map fun e => (AF44.evenIdx e.1, AF44.evenIdx e.2))) w
    have hw_even : ∀ j : Fin (2 ^ m),
        w (AF44.sing (AF44.evenIdx j)) =
          (1 / 2 : ℂ) * (v (AF44.sing (AF44.evenIdx j)) + v (AF44.sing (AF44.oddIdx j))) := by
      intro j
      have h := AF44.pairLayer_k1_aux m (List.finRange (2 ^ m)) (List.nodup_finRange _) v (AF44.evenIdx j)
      have hq : (⟨(AF44.evenIdx j).val / 2, AF44.half_lt (AF44.evenIdx j)⟩ : Fin (2 ^ m)) = j := by
        apply Fin.ext; simp [AF44.evenIdx]
      simpa [w, AF44.pairLayer, hq, List.mem_finRange] using h
    have hw_odd : ∀ j : Fin (2 ^ m),
        w (AF44.sing (AF44.oddIdx j)) =
          (1 / 2 : ℂ) * (v (AF44.sing (AF44.evenIdx j)) + v (AF44.sing (AF44.oddIdx j))) := by
      intro j
      have h := AF44.pairLayer_k1_aux m (List.finRange (2 ^ m)) (List.nodup_finRange _) v (AF44.oddIdx j)
      have hq : (⟨(AF44.oddIdx j).val / 2, AF44.half_lt (AF44.oddIdx j)⟩ : Fin (2 ^ m)) = j := by
        apply Fin.ext; simp [AF44.oddIdx]; omega
      simpa [w, AF44.pairLayer, hq, List.mem_finRange] using h
    have hsum_split : (Finset.univ.sum fun j : Fin (2 ^ m) =>
        (v (AF44.sing (AF44.evenIdx j)) + v (AF44.sing (AF44.oddIdx j)))) = Finset.univ.sum v := by
      have h1 := Fintype.sum_equiv (Equiv.ofBijective (@AF44.sing (2 ^ (m + 1))) (AF44.sing_bijective _))
        (fun y => v (AF44.sing y)) v (fun _ => rfl)
      rw [← h1]
      let e : (Bool × Fin (2 ^ m)) ≃ Fin (2 ^ (m + 1)) :=
        { toFun := fun p => if p.1 then AF44.oddIdx p.2 else AF44.evenIdx p.2
          invFun := fun y => (decide (y.val % 2 = 1), ⟨y.val / 2, AF44.half_lt y⟩)
          left_inv := fun ⟨b, j⟩ => by
            cases b
            · ext
              · simp [AF44.evenIdx]
              · simp [AF44.evenIdx]
            · ext
              · simp [AF44.oddIdx]
              · simp [AF44.oddIdx]; omega
          right_inv := fun y => by
            apply Fin.ext
            by_cases hp : y.val % 2 = 1
            · simp [hp, AF44.oddIdx]; omega
            · simp [hp, AF44.evenIdx]; omega }
      rw [← Fintype.sum_equiv e (fun p => v (AF44.sing (e p))) (fun y => v (AF44.sing y)) (fun _ => rfl)]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [e]; ring
    have hsum_w : (Finset.univ.sum fun s : AF44.Config (2 ^ m) 1 =>
        w ⟨s.val.map ⟨AF44.evenIdx, AF44.evenIdx_injective⟩, by simp [s.property]⟩) =
        (1 / 2 : ℂ) * Finset.univ.sum v := by
      have h1 := Fintype.sum_equiv (Equiv.ofBijective (@AF44.sing (2 ^ m)) (AF44.sing_bijective _))
        (fun j => w (AF44.sing (AF44.evenIdx j)))
        (fun s => w ⟨s.val.map ⟨AF44.evenIdx, AF44.evenIdx_injective⟩, by simp [s.property]⟩)
        (fun j => by apply congrArg w; apply Subtype.ext; simp [AF44.sing])
      rw [← h1]
      simp_rw [hw_even]
      rw [← Finset.mul_sum, hsum_split]
    have hsum_w_odd : (Finset.univ.sum fun s : AF44.Config (2 ^ m) 1 =>
        w₁ ⟨s.val.map ⟨AF44.oddIdx, AF44.oddIdx_injective⟩, by simp [s.property]⟩) =
        (1 / 2 : ℂ) * Finset.univ.sum v := by
      have h1 := Fintype.sum_equiv (Equiv.ofBijective (@AF44.sing (2 ^ m)) (AF44.sing_bijective _))
        (fun j => w₁ (AF44.sing (AF44.oddIdx j)))
        (fun s => w₁ ⟨s.val.map ⟨AF44.oddIdx, AF44.oddIdx_injective⟩, by simp [s.property]⟩)
        (fun j => by apply congrArg w₁; apply Subtype.ext; simp [AF44.sing])
      rw [← h1]
      have hw1_odd : ∀ j : Fin (2 ^ m), w₁ (AF44.sing (AF44.oddIdx j)) = w (AF44.sing (AF44.oddIdx j)) := by
        intro j
        exact (AF44.patMat_map_sing AF44.evenIdx AF44.evenIdx_injective (AF44.bfGates m) w).2
          (AF44.oddIdx j) (fun a => AF44.evenIdx_ne_oddIdx a j)
      simp_rw [hw1_odd, hw_odd]
      rw [← Finset.mul_sum, hsum_split]
    let q : Fin (2 ^ m) := ⟨x.val / 2, AF44.half_lt x⟩
    by_cases hp : x.val % 2 = 0
    · have hxe : x = AF44.evenIdx q := by apply Fin.ext; simp [AF44.evenIdx, q]; omega
      rw [hxe]
      rw [(AF44.patMat_map_sing AF44.oddIdx AF44.oddIdx_injective (AF44.bfGates m) w₁).2
        (AF44.evenIdx q) (fun a => (AF44.evenIdx_ne_oddIdx q a).symm)]
      dsimp only [w₁]
      rw [(AF44.patMat_map_sing AF44.evenIdx AF44.evenIdx_injective (AF44.bfGates m) w).1 q]
      rw [ih _ (AF44.sing q), hsum_w]
      push_cast [pow_succ]
      ring
    · have hxo : x = AF44.oddIdx q := by apply Fin.ext; simp [AF44.oddIdx, q]; omega
      rw [hxo]
      rw [(AF44.patMat_map_sing AF44.oddIdx AF44.oddIdx_injective (AF44.bfGates m) w₁).1 q]
      rw [ih _ (AF44.sing q), hsum_w_odd]
      push_cast [pow_succ]
      ring

-- k = 2 explicit eigenvector
private def AF44.sameParity {n : ℕ} (s : AF44.Config n 2) : Prop :=
  ∀ x ∈ s.val, ∀ y ∈ s.val, x.val % 2 = y.val % 2

private def AF44.samePair {n : ℕ} (s : AF44.Config n 2) : Prop :=
  ∀ x ∈ s.val, ∀ y ∈ s.val, x.val / 2 = y.val / 2

private noncomputable def AF44.eigVec (m : ℕ) (s : AF44.Config (2 ^ (m + 1)) 2) : ℂ :=
  by classical
  exact if AF44.sameParity s then (2 ^ m : ℂ) else -((2 ^ m : ℂ) - 1)

private noncomputable def AF44.afterPair (m : ℕ) (l : List (Fin (2 ^ m)))
    (s : AF44.Config (2 ^ (m + 1)) 2) : ℂ :=
  by classical
  exact if AF44.samePair s then -((2 ^ m : ℂ) - 1)
    else if ∃ x ∈ s.val, ∃ j ∈ l, x.val / 2 = j.val then (1 / 2 : ℂ)
    else AF44.eigVec m s

private lemma AF44.swap_pair_div {m : ℕ} (j : Fin (2 ^ m)) (x : Fin (2 ^ (m + 1))) :
    (Equiv.swap (AF44.evenIdx j) (AF44.oddIdx j) x).val / 2 = x.val / 2 := by
  by_cases h1 : x = AF44.evenIdx j
  · subst h1; simp [AF44.evenIdx, AF44.oddIdx]; omega
  · by_cases h2 : x = AF44.oddIdx j
    · subst h2; simp [AF44.evenIdx, AF44.oddIdx]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

private lemma AF44.swap_pair_mod {m : ℕ} (j : Fin (2 ^ m)) (x : Fin (2 ^ (m + 1))) :
    (Equiv.swap (AF44.evenIdx j) (AF44.oddIdx j) x).val % 2 =
      if x.val / 2 = j.val then 1 - x.val % 2 else x.val % 2 := by
  by_cases h1 : x = AF44.evenIdx j
  · subst h1; simp [AF44.evenIdx, AF44.oddIdx]
  · by_cases h2 : x = AF44.oddIdx j
    · subst h2; simp [AF44.evenIdx, AF44.oddIdx]; omega
    · have hne : x.val / 2 ≠ j.val := by
        intro heq
        by_cases hp : x.val % 2 = 0
        · exact h1 (Fin.ext (by simp [AF44.evenIdx]; omega))
        · exact h2 (Fin.ext (by simp [AF44.oddIdx]; omega))
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2, if_neg hne]

private lemma AF44.gate_afterPair (m : ℕ) (j : Fin (2 ^ m)) (l : List (Fin (2 ^ m))) :
    Matrix.mulVec (AF44.gateMat (2 ^ (m + 1)) 2 (AF44.evenIdx j, AF44.oddIdx j))
      (AF44.afterPair m l) = AF44.afterPair m (l ++ [j]) := by
  classical
  funext s
  rw [AF44.gateMat_mulVec]
  set s' := AF44.swapCfg (AF44.evenIdx j) (AF44.oddIdx j) s
  have hsp_iff : AF44.samePair s' ↔ AF44.samePair s := by
    simp only [AF44.samePair, s', AF44.swapCfg, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h x hx y hy
      have := h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rwa [AF44.swap_pair_div, AF44.swap_pair_div] at this
    · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      rw [AF44.swap_pair_div, AF44.swap_pair_div]
      exact h x hx y hy
  have hmem_iff : ∀ ls : List (Fin (2 ^ m)),
      (∃ x ∈ s'.val, ∃ k ∈ ls, x.val / 2 = k.val) ↔ (∃ x ∈ s.val, ∃ k ∈ ls, x.val / 2 = k.val) := by
    intro ls
    simp only [s', AF44.swapCfg, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, k, hk, heq⟩
      rw [AF44.swap_pair_div] at heq
      exact ⟨x, hx, k, hk, heq⟩
    · rintro ⟨x, hx, k, hk, heq⟩
      refine ⟨_, ⟨x, hx, rfl⟩, k, hk, ?_⟩
      rwa [AF44.swap_pair_div]
  by_cases hsp : AF44.samePair s
  · have hsp' : AF44.samePair s' := hsp_iff.mpr hsp
    simp only [AF44.afterPair, hsp, hsp', ↓reduceIte]
    ring
  · have hsp' : ¬ AF44.samePair s' := mt hsp_iff.mp hsp
    by_cases htouch : ∃ x ∈ s.val, x.val / 2 = j.val
    · have hin_rhs : ∃ x ∈ s.val, ∃ k ∈ l ++ [j], x.val / 2 = k.val := by
        rcases htouch with ⟨x, hx, hxj⟩
        exact ⟨x, hx, j, by simp, hxj⟩
      by_cases hl : ∃ x ∈ s.val, ∃ k ∈ l, x.val / 2 = k.val
      · have hl' : ∃ x ∈ s'.val, ∃ k ∈ l, x.val / 2 = k.val := (hmem_iff l).mpr hl
        simp only [AF44.afterPair, hsp, hsp', hl, hl', hin_rhs, ↓reduceIte]
        ring
      · have hl' : ¬ ∃ x ∈ s'.val, ∃ k ∈ l, x.val / 2 = k.val := mt (hmem_iff l).mp hl
        simp only [AF44.afterPair, hsp, hsp', hl, hl', hin_rhs, ↓reduceIte]
        -- s and s' have opposite sameParity!
        obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp s.property
        have hdiv_ne : x.val / 2 ≠ y.val / 2 := by
          intro heq
          apply hsp
          intro a ha b hb
          rw [hs] at ha hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | exact heq | exact heq.symm
        have hpar_iff : AF44.sameParity s ↔ x.val % 2 = y.val % 2 := by
          simp only [AF44.sameParity, hs, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro h; exact h x (Or.inl rfl) y (Or.inr rfl)
          · rintro h a (rfl | rfl) b (rfl | rfl) <;> first | rfl | exact h | exact h.symm
        have hs' : s'.val = {Equiv.swap (AF44.evenIdx j) (AF44.oddIdx j) x,
            Equiv.swap (AF44.evenIdx j) (AF44.oddIdx j) y} := by
          simp [s', AF44.swapCfg, hs]
        have hpar'_iff : AF44.sameParity s' ↔
            (Equiv.swap (AF44.evenIdx j) (AF44.oddIdx j) x).val % 2 =
            (Equiv.swap (AF44.evenIdx j) (AF44.oddIdx j) y).val % 2 := by
          simp only [AF44.sameParity, hs', Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro h; exact h _ (Or.inl rfl) _ (Or.inr rfl)
          · rintro h a (rfl | rfl) b (rfl | rfl) <;> first | rfl | exact h | exact h.symm
        have hxj_or : x.val / 2 = j.val ∨ y.val / 2 = j.val := by
          rcases htouch with ⟨z, hz, hzj⟩
          rw [hs] at hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Or.inl hzj
          · exact Or.inr hzj
        have hopp : AF44.sameParity s' ↔ ¬ AF44.sameParity s := by
          rw [hpar_iff, hpar'_iff, AF44.swap_pair_mod, AF44.swap_pair_mod]
          rcases hxj_or with hxj | hyj
          · have hyne : y.val / 2 ≠ j.val := by omega
            rw [if_pos hxj, if_neg hyne]
            omega
          · have hxne : x.val / 2 ≠ j.val := by omega
            rw [if_neg hxne, if_pos hyj]
            omega
        by_cases hp : AF44.sameParity s
        · have hp' : ¬ AF44.sameParity s' := fun h => hopp.mp h hp
          simp only [AF44.eigVec, hp, hp', ↓reduceIte]
          ring
        · have hp' : AF44.sameParity s' := hopp.mpr hp
          simp only [AF44.eigVec, hp, hp', ↓reduceIte]
          ring
    · have hs'_eq : s' = s := by
        apply Subtype.ext
        ext z
        simp only [s', AF44.swapCfg, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨w, hw, rfl⟩
          have hwj : w.val / 2 ≠ j.val := fun h => htouch ⟨w, hw, h⟩
          have h1 : w ≠ AF44.evenIdx j := fun h => hwj (by rw [h]; simp [AF44.evenIdx])
          have h2 : w ≠ AF44.oddIdx j := fun h => hwj (by rw [h]; simp [AF44.oddIdx]; omega)
          rwa [Equiv.swap_apply_of_ne_of_ne h1 h2]
        · intro hz
          have hzj : z.val / 2 ≠ j.val := fun h => htouch ⟨z, hz, h⟩
          have h1 : z ≠ AF44.evenIdx j := fun h => hzj (by rw [h]; simp [AF44.evenIdx])
          have h2 : z ≠ AF44.oddIdx j := fun h => hzj (by rw [h]; simp [AF44.oddIdx]; omega)
          exact ⟨z, hz, Equiv.swap_apply_of_ne_of_ne h1 h2⟩
      have hiff_l : (∃ x ∈ s.val, ∃ k ∈ l ++ [j], x.val / 2 = k.val) ↔
          (∃ x ∈ s.val, ∃ k ∈ l, x.val / 2 = k.val) := by
        constructor
        · rintro ⟨x, hx, k, hk, hxk⟩
          simp only [List.mem_append, List.mem_singleton] at hk
          rcases hk with hk | rfl
          · exact ⟨x, hx, k, hk, hxk⟩
          · exact absurd ⟨x, hx, hxk⟩ htouch
        · rintro ⟨x, hx, k, hk, hxk⟩
          exact ⟨x, hx, k, by simp [hk], hxk⟩
      rw [hs'_eq]
      simp only [AF44.afterPair, hsp, hiff_l, ↓reduceIte]
      ring

private lemma AF44.pairLayer_k2 (m : ℕ) :
    Matrix.mulVec (AF44.patMat (2 ^ (m + 1)) 2 (AF44.pairLayer m)) (AF44.eigVec m) =
      AF44.afterPair m (List.finRange (2 ^ m)) := by
  have hgen : ∀ l : List (Fin (2 ^ m)),
      Matrix.mulVec (AF44.patMat (2 ^ (m + 1)) 2 (l.map fun j => (AF44.evenIdx j, AF44.oddIdx j)))
        (AF44.eigVec m) = AF44.afterPair m l := by
    intro l
    induction l using List.reverseRecOn with
    | nil =>
      classical
      funext s
      rw [List.map_nil, AF44.patMat_nil, Matrix.one_mulVec]
      simp only [AF44.afterPair, List.not_mem_nil, false_and, exists_false, and_false, ↓reduceIte]
      by_cases hsp : AF44.samePair s
      · simp only [hsp, ↓reduceIte]
        have hnp : ¬ AF44.sameParity s := by
          intro hp
          obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp s.property
          have hdiv : x.val / 2 = y.val / 2 := hsp x (by rw [hs]; simp) y (by rw [hs]; simp)
          have hmod : x.val % 2 = y.val % 2 := hp x (by rw [hs]; simp) y (by rw [hs]; simp)
          exact hxy (Fin.ext (by omega))
        simp [AF44.eigVec, hnp]
      · simp only [hsp, ↓reduceIte]
    | append_singleton ls j ih =>
      rw [List.map_append, List.map_singleton, AF44.patMat_mulVec_append, ih]
      have h1 : AF44.patMat (2 ^ (m + 1)) 2 [(AF44.evenIdx j, AF44.oddIdx j)] =
          AF44.gateMat (2 ^ (m + 1)) 2 (AF44.evenIdx j, AF44.oddIdx j) := by
        simp [AF44.patMat]
      rw [h1]
      exact AF44.gate_afterPair m j ls
  exact hgen (List.finRange (2 ^ m))

private def AF44.mixedPair {m : ℕ} (j k : Fin (2 ^ m)) : AF44.Config (2 ^ (m + 1)) 2 :=
  ⟨{AF44.evenIdx j, AF44.oddIdx k}, Finset.card_pair (AF44.evenIdx_ne_oddIdx j k)⟩

private lemma AF44.evenGates_k2_mixed (m : ℕ) (k : Fin (2 ^ m))
    (gates : List (Fin (2 ^ m) × Fin (2 ^ m))) (w : AF44.Config (2 ^ (m + 1)) 2 → ℂ) :
    ∀ j : Fin (2 ^ m),
      Matrix.mulVec (AF44.patMat (2 ^ (m + 1)) 2 (gates.map fun e => (AF44.evenIdx e.1, AF44.evenIdx e.2)))
        w (AF44.mixedPair j k) =
      Matrix.mulVec (AF44.patMat (2 ^ m) 1 gates)
        (fun s => w ⟨s.val.map ⟨AF44.evenIdx, AF44.evenIdx_injective⟩ ∪ {AF44.oddIdx k}, by
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp s.property
          rw [hx]; simp [Finset.card_pair (AF44.evenIdx_ne_oddIdx x k)]⟩)
        (AF44.sing j) := by
  induction gates generalizing w with
  | nil =>
    intro j
    simp only [List.map_nil, AF44.patMat_nil, Matrix.one_mulVec]
    apply congrArg w; apply Subtype.ext; ext z; simp [AF44.mixedPair, AF44.sing]
  | cons e es ih =>
    intro j
    simp only [List.map_cons, AF44.patMat_cons, ← Matrix.mulVec_mulVec]
    let w' := Matrix.mulVec (AF44.gateMat (2 ^ (m + 1)) 2 (AF44.evenIdx e.1, AF44.evenIdx e.2)) w
    rw [ih w' j]
    have hfun : (fun s : AF44.Config (2 ^ m) 1 =>
        w' ⟨s.val.map ⟨AF44.evenIdx, AF44.evenIdx_injective⟩ ∪ {AF44.oddIdx k}, by
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp s.property
          rw [hx]; simp [Finset.card_pair (AF44.evenIdx_ne_oddIdx x k)]⟩) =
        Matrix.mulVec (AF44.gateMat (2 ^ m) 1 e)
          (fun s => w ⟨s.val.map ⟨AF44.evenIdx, AF44.evenIdx_injective⟩ ∪ {AF44.oddIdx k}, by
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp s.property
            rw [hx]; simp [Finset.card_pair (AF44.evenIdx_ne_oddIdx x k)]⟩) := by
      funext s
      obtain ⟨x, rfl⟩ := (AF44.sing_bijective (2 ^ m)).2 s
      have heq1 : (⟨(AF44.sing x).val.map ⟨AF44.evenIdx, AF44.evenIdx_injective⟩ ∪ {AF44.oddIdx k}, by
          simp [AF44.sing, Finset.card_pair (AF44.evenIdx_ne_oddIdx x k)]⟩ : AF44.Config (2 ^ (m + 1)) 2) =
          AF44.mixedPair x k := by apply Subtype.ext; ext z; simp [AF44.mixedPair, AF44.sing]
      rw [heq1]
      simp only [w', AF44.gateMat_mulVec, AF44.swapCfg_sing]
      have hsw_pair : AF44.swapCfg (AF44.evenIdx e.1) (AF44.evenIdx e.2) (AF44.mixedPair x k) =
          AF44.mixedPair (Equiv.swap e.1 e.2 x) k := by
        apply Subtype.ext
        have hodd : Equiv.swap (AF44.evenIdx e.1) (AF44.evenIdx e.2) (AF44.oddIdx k) = AF44.oddIdx k :=
          Equiv.swap_apply_of_ne_of_ne (AF44.evenIdx_ne_oddIdx e.1 k).symm (AF44.evenIdx_ne_oddIdx e.2 k).symm
        have heven : Equiv.swap (AF44.evenIdx e.1) (AF44.evenIdx e.2) (AF44.evenIdx x) =
            AF44.evenIdx (Equiv.swap e.1 e.2 x) := by
          by_cases h1 : x = e.1
          · subst h1; simp
          · by_cases h2 : x = e.2
            · subst h2; simp
            · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (AF44.evenIdx_injective h))
                    (fun h => h2 (AF44.evenIdx_injective h)),
                  Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp [AF44.swapCfg, AF44.mixedPair, hodd, heven]
      rw [hsw_pair]
      have heq2 : (⟨(AF44.sing (Equiv.swap e.1 e.2 x)).val.map ⟨AF44.evenIdx, AF44.evenIdx_injective⟩ ∪ {AF44.oddIdx k}, by
          simp [AF44.sing, Finset.card_pair (AF44.evenIdx_ne_oddIdx _ k)]⟩ : AF44.Config (2 ^ (m + 1)) 2) =
          AF44.mixedPair (Equiv.swap e.1 e.2 x) k := by apply Subtype.ext; ext z; simp [AF44.mixedPair, AF44.sing]
      rw [heq1, heq2]
    rw [hfun]

private lemma AF44.bfGates_k2_eig (m : ℕ) :
    Matrix.mulVec (AF44.patMat (2 ^ (m + 1)) 2 (AF44.bfGates (m + 1))) (AF44.eigVec m) =
      (1 / (2 ^ (m + 1) : ℂ)) • AF44.eigVec m := by
  classical
  simp only [AF44.bfGates, AF44.patMat_mulVec_append, AF44.pairLayer_k2]
  set w := AF44.afterPair m (List.finRange (2 ^ m))
  have hw_val : ∀ s : AF44.Config (2 ^ (m + 1)) 2,
      w s = if AF44.samePair s then -((2 ^ m : ℂ) - 1) else (1 / 2 : ℂ) := by
    intro s
    simp only [w, AF44.afterPair]
    by_cases hsp : AF44.samePair s
    · simp [hsp]
    · simp only [hsp, ↓reduceIte]
      have hex : ∃ x ∈ s.val, ∃ j ∈ List.finRange (2 ^ m), x.val / 2 = j.val := by
        obtain ⟨x, _, _, hs⟩ := Finset.card_eq_two.mp s.property
        exact ⟨x, by rw [hs]; simp, ⟨x.val / 2, AF44.half_lt x⟩, List.mem_finRange _, rfl⟩
      rw [if_pos hex]
  have hw1_eq : Matrix.mulVec (AF44.patMat (2 ^ (m + 1)) 2
      ((AF44.bfGates m).map fun e => (AF44.evenIdx e.1, AF44.evenIdx e.2))) w =
      (1 / (2 ^ (m + 1) : ℂ)) • AF44.eigVec m := by
    funext s
    by_cases hp : AF44.sameParity s
    · have hpres : ∀ e ∈ (AF44.bfGates m).map (fun e => (AF44.evenIdx e.1, AF44.evenIdx e.2)),
          ∀ t : AF44.Config (2 ^ (m + 1)) 2, AF44.sameParity t →
            AF44.sameParity (AF44.swapCfg e.1 e.2 t) := by
        intro e he t ht
        simp only [List.mem_map] at he
        rcases he with ⟨e', _, rfl⟩
        have hmod : ∀ z : Fin (2 ^ (m + 1)),
            (Equiv.swap (AF44.evenIdx e'.1) (AF44.evenIdx e'.2) z).val % 2 = z.val % 2 := by
          intro z
          by_cases h1 : z = AF44.evenIdx e'.1
          · subst h1; simp [AF44.evenIdx]
          · by_cases h2 : z = AF44.evenIdx e'.2
            · subst h2; simp [AF44.evenIdx]
            · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
        simp only [AF44.sameParity, AF44.swapCfg, Finset.mem_map, Equiv.coe_toEmbedding]
        rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
        rw [hmod, hmod]
        exact ht a ha b hb
      have hconst : ∀ t : AF44.Config (2 ^ (m + 1)) 2, AF44.sameParity t → w t = (1 / 2 : ℂ) := by
        intro t ht
        rw [hw_val]
        have hnp : ¬ AF44.samePair t := by
          intro hsp
          obtain ⟨x, y, hxy, hts⟩ := Finset.card_eq_two.mp t.property
          have hdiv := hsp x (by rw [hts]; simp) y (by rw [hts]; simp)
          have hmod := ht x (by rw [hts]; simp) y (by rw [hts]; simp)
          exact hxy (Fin.ext (by omega))
        simp [hnp]
      rw [AF44.patMat_mulVec_const_on _ AF44.sameParity (1 / 2 : ℂ) w hpres hconst s hp]
      simp only [Pi.smul_apply, smul_eq_mul, AF44.eigVec, hp, ↓reduceIte]
      have hpow : (2 ^ (m + 1) : ℂ) = 2 * (2 ^ m : ℂ) := by push_cast [pow_succ]; ring
      rw [hpow]
      have hne0 : (2 ^ m : ℂ) ≠ 0 := pow_ne_zero m (by norm_num)
      field_simp
    · -- Opposite parity: s = mixedPair j k
      obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp s.property
      have hmod_ne : x.val % 2 ≠ y.val % 2 := by
        intro heq
        apply hp
        intro a ha b hb
        rw [hs] at ha hb
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | exact heq | exact heq.symm
      obtain ⟨j, k, hs_eq⟩ : ∃ j k : Fin (2 ^ m), s = AF44.mixedPair j k := by
        by_cases hx0 : x.val % 2 = 0
        · let j : Fin (2 ^ m) := ⟨x.val / 2, AF44.half_lt x⟩
          let k : Fin (2 ^ m) := ⟨y.val / 2, AF44.half_lt y⟩
          refine ⟨j, k, ?_⟩
          apply Subtype.ext
          have hx' : x = AF44.evenIdx j := by apply Fin.ext; simp [AF44.evenIdx, j]; omega
          have hy' : y = AF44.oddIdx k := by apply Fin.ext; simp [AF44.oddIdx, k]; omega
          rw [hs, hx', hy']; rfl
        · let j : Fin (2 ^ m) := ⟨y.val / 2, AF44.half_lt y⟩
          let k : Fin (2 ^ m) := ⟨x.val / 2, AF44.half_lt x⟩
          refine ⟨j, k, ?_⟩
          apply Subtype.ext
          have hy' : y = AF44.evenIdx j := by apply Fin.ext; simp [AF44.evenIdx, j]; omega
          have hx' : x = AF44.oddIdx k := by apply Fin.ext; simp [AF44.oddIdx, k]; omega
          rw [hs, hx', hy', Finset.pair_comm]; rfl
      rw [hs_eq, AF44.evenGates_k2_mixed, AF44.bfGates_k1]
      have hsum : (Finset.univ.sum fun t : AF44.Config (2 ^ m) 1 =>
          w ⟨t.val.map ⟨AF44.evenIdx, AF44.evenIdx_injective⟩ ∪ {AF44.oddIdx k}, by
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp t.property
            rw [ha]; simp [Finset.card_pair (AF44.evenIdx_ne_oddIdx a k)]⟩) =
          -((2 ^ m : ℂ) - 1) / 2 := by
        have h1 := Fintype.sum_equiv (Equiv.ofBijective (@AF44.sing (2 ^ m)) (AF44.sing_bijective _))
          (fun a => w (AF44.mixedPair a k))
          (fun t => w ⟨t.val.map ⟨AF44.evenIdx, AF44.evenIdx_injective⟩ ∪ {AF44.oddIdx k}, by
            obtain ⟨a, ha⟩ := Finset.card_eq_one.mp t.property
            rw [ha]; simp [Finset.card_pair (AF44.evenIdx_ne_oddIdx a k)]⟩)
          (fun a => by apply congrArg w; apply Subtype.ext; ext z; simp [AF44.mixedPair, AF44.sing])
        rw [← h1]
        have hterm : ∀ a : Fin (2 ^ m), w (AF44.mixedPair a k) =
            if a = k then -((2 ^ m : ℂ) - 1) else (1 / 2 : ℂ) := by
          intro a
          rw [hw_val]
          have hiff : AF44.samePair (AF44.mixedPair a k) ↔ a = k := by
            simp only [AF44.samePair, AF44.mixedPair, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · intro h
              have hdiv := h (AF44.evenIdx a) (Or.inl rfl) (AF44.oddIdx k) (Or.inr rfl)
              simp only [AF44.evenIdx, AF44.oddIdx] at hdiv
              exact Fin.ext (by omega)
            · rintro rfl u (rfl | rfl) v (rfl | rfl) <;> simp [AF44.evenIdx, AF44.oddIdx] <;> try omega
          simp [hiff]
        simp_rw [hterm]
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const]
        have hc1 : (Finset.univ.filter (fun a : Fin (2 ^ m) => a = k)).card = 1 := by
          simp [Finset.filter_eq']
        have hc2 : (Finset.univ.filter (fun a : Fin (2 ^ m) => ¬ a = k)).card = 2 ^ m - 1 := by
          have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 ^ m))))
            (p := fun a => a = k)
          simp only [Finset.card_univ, Fintype.card_fin, hc1] at this
          omega
        rw [hc1, hc2, nsmul_eq_mul, nsmul_eq_mul]
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        rw [Nat.cast_sub hpos]
        push_cast
        ring
      rw [hsum]
      simp only [Pi.smul_apply, smul_eq_mul, AF44.eigVec, ← hs_eq, hp, ↓reduceIte]
      have hpow : (2 ^ (m + 1) : ℂ) = 2 * (2 ^ m : ℂ) := by push_cast [pow_succ]; ring
      rw [hpow]
      have hne0 : (2 ^ m : ℂ) ≠ 0 := pow_ne_zero m (by norm_num)
      field_simp
  rw [hw1_eq]
  apply AF44.patMat_mulVec_invariant
  intro e he s
  simp only [List.mem_map] at he
  rcases he with ⟨e', _, rfl⟩
  have hmod : ∀ z : Fin (2 ^ (m + 1)),
      (Equiv.swap (AF44.oddIdx e'.1) (AF44.oddIdx e'.2) z).val % 2 = z.val % 2 := by
    intro z
    by_cases h1 : z = AF44.oddIdx e'.1
    · subst h1; simp [AF44.oddIdx]
    · by_cases h2 : z = AF44.oddIdx e'.2
      · subst h2; simp [AF44.oddIdx]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hp_iff : AF44.sameParity (AF44.swapCfg (AF44.oddIdx e'.1) (AF44.oddIdx e'.2) s) ↔
      AF44.sameParity s := by
    simp only [AF44.sameParity, AF44.swapCfg, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · intro h a ha b hb
      have := h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rwa [hmod, hmod] at this
    · rintro h _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      rw [hmod, hmod]
      exact h a ha b hb
  simp only [Pi.smul_apply, smul_eq_mul, AF44.eigVec, hp_iff]

private lemma AF44.eigVec_ne_zero (m : ℕ) (hm : 1 ≤ m) : AF44.eigVec m ≠ 0 := by
  classical
  intro h
  have h2m : 2 ≤ 2 ^ m := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  let s0 : AF44.Config (2 ^ (m + 1)) 2 :=
    ⟨{AF44.evenIdx ⟨0, by omega⟩, AF44.evenIdx ⟨1, by omega⟩},
      Finset.card_pair (fun heq => by have := AF44.evenIdx_injective heq; simp at this)⟩
  have hsp : AF44.sameParity s0 := by
    intro a ha b hb
    simp only [s0, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [AF44.evenIdx]
  have hv := congrFun h s0
  simp only [AF44.eigVec, hsp, ↓reduceIte, Pi.zero_apply] at hv
  have hne : (2 ^ m : ℂ) ≠ 0 := pow_ne_zero m (by norm_num)
  exact hne hv

private lemma AF44.eigVec_sum_zero (m : ℕ) : Finset.univ.sum (AF44.eigVec m) = 0 := by
  classical
  have hsum : Finset.univ.sum (AF44.eigVec m) =
      ((Finset.univ.filter (fun s : AF44.Config (2 ^ (m + 1)) 2 => AF44.sameParity s)).card : ℂ) * (2 ^ m : ℂ) +
      ((Finset.univ.filter (fun s : AF44.Config (2 ^ (m + 1)) 2 => ¬ AF44.sameParity s)).card : ℂ) * (-((2 ^ m : ℂ) - 1)) := by
    unfold AF44.eigVec
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  rw [hsum]
  have hmixed_card : (Finset.univ.filter (fun s : AF44.Config (2 ^ (m + 1)) 2 => ¬ AF44.sameParity s)).card =
      2 ^ m * 2 ^ m := by
    let f : Fin (2 ^ m) × Fin (2 ^ m) → AF44.Config (2 ^ (m + 1)) 2 :=
      fun p => AF44.mixedPair p.1 p.2
    have hbij : Finset.univ.image f =
        Finset.univ.filter (fun s : AF44.Config (2 ^ (m + 1)) 2 => ¬ AF44.sameParity s) := by
      ext s
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, f]
      constructor
      · rintro ⟨⟨j, k⟩, rfl⟩ hp
        have h := hp (AF44.evenIdx j) (by simp [AF44.mixedPair]) (AF44.oddIdx k) (by simp [AF44.mixedPair])
        simp [AF44.evenIdx, AF44.oddIdx] at h
      · intro hnp
        obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp s.property
        have hmod_ne : x.val % 2 ≠ y.val % 2 := by
          intro heq
          apply hnp
          intro a ha b hb
          rw [hs] at ha hb
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> first | rfl | exact heq | exact heq.symm
        by_cases hx0 : x.val % 2 = 0
        · let j : Fin (2 ^ m) := ⟨x.val / 2, AF44.half_lt x⟩
          let k : Fin (2 ^ m) := ⟨y.val / 2, AF44.half_lt y⟩
          refine ⟨(j, k), ?_⟩
          apply Subtype.ext
          have hx' : x = AF44.evenIdx j := by apply Fin.ext; simp [AF44.evenIdx, j]; omega
          have hy' : y = AF44.oddIdx k := by apply Fin.ext; simp [AF44.oddIdx, k]; omega
          rw [hs, hx', hy']; rfl
        · let j : Fin (2 ^ m) := ⟨y.val / 2, AF44.half_lt y⟩
          let k : Fin (2 ^ m) := ⟨x.val / 2, AF44.half_lt x⟩
          refine ⟨(j, k), ?_⟩
          apply Subtype.ext
          have hy' : y = AF44.evenIdx j := by apply Fin.ext; simp [AF44.evenIdx, j]; omega
          have hx' : x = AF44.oddIdx k := by apply Fin.ext; simp [AF44.oddIdx, k]; omega
          rw [hs, hx', hy', Finset.pair_comm]; rfl
    have hinj : Function.Injective f := by
      rintro ⟨j₁, k₁⟩ ⟨j₂, k₂⟩ h
      have hv : ({AF44.evenIdx j₁, AF44.oddIdx k₁} : Finset (Fin (2 ^ (m + 1)))) =
          {AF44.evenIdx j₂, AF44.oddIdx k₂} := congrArg Subtype.val h
      have hj : AF44.evenIdx j₁ ∈ ({AF44.evenIdx j₂, AF44.oddIdx k₂} : Finset _) := by rw [← hv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      have hj' : j₁ = j₂ := by
        rcases hj with h1 | h2
        · exact AF44.evenIdx_injective h1
        · exact absurd h2 (AF44.evenIdx_ne_oddIdx j₁ k₂)
      have hk : AF44.oddIdx k₁ ∈ ({AF44.evenIdx j₂, AF44.oddIdx k₂} : Finset _) := by rw [← hv]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      have hk' : k₁ = k₂ := by
        rcases hk with h1 | h2
        · exact absurd h1.symm (AF44.evenIdx_ne_oddIdx j₂ k₁)
        · exact AF44.oddIdx_injective h2
      rw [hj', hk']
    rw [← hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  have htot : (Finset.univ : Finset (AF44.Config (2 ^ (m + 1)) 2)).card =
      (2 ^ (m + 1)).choose 2 := by
    rw [Finset.card_univ, Fintype.card_subtype]
    have hpow : (Finset.univ.filter (fun s : Finset (Fin (2 ^ (m + 1))) => s.card = 2)) =
        (Finset.univ : Finset (Fin (2 ^ (m + 1)))).powersetCard 2 := by
      ext s; simp [Finset.mem_powersetCard]
    rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have hsame_card : (Finset.univ.filter (fun s : AF44.Config (2 ^ (m + 1)) 2 => AF44.sameParity s)).card =
      2 ^ m * (2 ^ m - 1) := by
    have hadd := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (AF44.Config (2 ^ (m + 1)) 2))) (p := AF44.sameParity)
    rw [hmixed_card, htot] at hadd
    have h2 : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ]; ring
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hch : (2 ^ (m + 1)).choose 2 = 2 ^ m * (2 ^ (m + 1) - 1) := by
      rw [Nat.choose_two_right, h2]
      have hmul2 : 2 * 2 ^ m * (2 * 2 ^ m - 1) = (2 ^ m * (2 * 2 ^ m - 1)) * 2 := by ring
      rw [hmul2, Nat.mul_div_cancel _ (by norm_num)]
    have hsplit : 2 ^ m * (2 ^ (m + 1) - 1) = 2 ^ m * (2 ^ m - 1) + 2 ^ m * 2 ^ m := by
      rw [h2]
      zify [hpos, show 1 ≤ 2 * 2 ^ m by omega]
      ring
    rw [hch, hsplit] at hadd
    exact Nat.add_right_cancel hadd
  rw [hsame_card, hmixed_card]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [Nat.cast_mul, Nat.cast_sub hpos]
  push_cast
  ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  intro htarget
  -- Build family: use bfGates m when n = 2^m (m >= 2), else starGates
  let family : (n : ℕ) → List (Fin n × Fin n) := fun n =>
    if h : ∃ m : ℕ, 2 ≤ m ∧ n = 2 ^ m then
      let m := Nat.find h
      have hm : n = 2 ^ m := (Nat.find_spec h).2
      hm ▸ AF44.bfGates m
    else if hn : 2 ≤ n then
      AF44.starGates n hn
    else []
  have hfam_bf : ∀ m : ℕ, 2 ≤ m → family (2 ^ m) = AF44.bfGates m := by
    intro m hm
    have hex : ∃ k : ℕ, 2 ≤ k ∧ 2 ^ m = 2 ^ k := ⟨m, hm, rfl⟩
    simp only [family, dif_pos hex]
    have hfind : Nat.find hex = m := by
      have hspec := Nat.find_spec hex
      exact (Nat.pow_right_injective (by norm_num : 1 < 2) hspec.2).symm
    generalize_proofs hpf
    revert hpf
    rw [hfind]
    intro _
    rfl
  have hvalid : ∀ n : ℕ, 2 ≤ n →
      (∀ edge ∈ family n, edge.1 ≠ edge.2) ∧
        (SimpleGraph.fromRel (fun i j => (i, j) ∈ family n)).Connected ∧
        (family n).length ≤ 1 * n ^ 2 := by
    intro n hn
    by_cases hex : ∃ m : ℕ, 2 ≤ m ∧ n = 2 ^ m
    · rcases hex with ⟨m, hm, rfl⟩
      rw [hfam_bf m hm, one_mul]
      exact ⟨AF44.bfGates_ne m, AF44.bfGates_connected m, AF44.bfGates_length_le m⟩
    · simp only [family, dif_neg hex, dif_pos hn, one_mul]
      exact ⟨AF44.starGates_ne n hn, AF44.starGates_connected n hn, AF44.starGates_length_le n hn⟩
  have hspec := htarget 1 2 family hvalid
  -- Compute gap bounds for n = 2^(m+1) (m >= 1)
  have hgap_diff : ∀ m : ℕ, 1 ≤ m →
      let n := 2 ^ (m + 1)
      let gap (k : ℕ) : ℝ :=
        1 - sSup {r : ℝ | ∃ (μ : ℂ) (v : AF44.Config n k → ℂ),
          v ≠ 0 ∧ Finset.sum Finset.univ v = 0 ∧
            Matrix.mulVec (AF44.patMat n k (family n)) v = μ • v ∧ r = ‖μ‖}
      gap 1 = 1 ∧ gap 2 ≤ 1 - 1 / (n : ℝ) := by
    intro m hm
    set n := 2 ^ (m + 1)
    have hfn : family n = AF44.bfGates (m + 1) := hfam_bf (m + 1) (by omega)
    constructor
    · -- gap 1 = 1 because every nontrivial eigenvalue is 0
      have hset : {r : ℝ | ∃ (μ : ℂ) (v : AF44.Config n 1 → ℂ),
          v ≠ 0 ∧ Finset.sum Finset.univ v = 0 ∧
            Matrix.mulVec (AF44.patMat n 1 (family n)) v = μ • v ∧ r = ‖μ‖} ⊆ {0} := by
        rintro r ⟨μ, v, hv, hsum, heig, rfl⟩
        rw [Set.mem_singleton_iff, norm_eq_zero]
        rw [hfn] at heig
        have hzero : Matrix.mulVec (AF44.patMat n 1 (AF44.bfGates (m + 1))) v = 0 := by
          funext s
          rw [AF44.bfGates_k1, hsum, mul_zero]; rfl
        rw [hzero] at heig
        have hex : ∃ s₀, v s₀ ≠ 0 := by
          by_contra h; push Not at h; exact hv (funext h)
        rcases hex with ⟨s₀, hs₀⟩
        have h0 := congrFun heig.symm s₀
        simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
        exact (mul_eq_zero.mp h0).resolve_right hs₀
      have hsup0 : sSup {r : ℝ | ∃ (μ : ℂ) (v : AF44.Config n 1 → ℂ),
          v ≠ 0 ∧ Finset.sum Finset.univ v = 0 ∧
            Matrix.mulVec (AF44.patMat n 1 (family n)) v = μ • v ∧ r = ‖μ‖} = 0 := by
        by_cases hempty : ({r : ℝ | ∃ (μ : ℂ) (v : AF44.Config n 1 → ℂ),
            v ≠ 0 ∧ Finset.sum Finset.univ v = 0 ∧
              Matrix.mulVec (AF44.patMat n 1 (family n)) v = μ • v ∧ r = ‖μ‖}).Nonempty
        · have heq : {r : ℝ | ∃ (μ : ℂ) (v : AF44.Config n 1 → ℂ),
              v ≠ 0 ∧ Finset.sum Finset.univ v = 0 ∧
                Matrix.mulVec (AF44.patMat n 1 (family n)) v = μ • v ∧ r = ‖μ‖} = {0} :=
            Set.Subset.antisymm hset (by rintro _ rfl; rcases hempty with ⟨r, hr⟩; rwa [Set.mem_singleton_iff.mp (hset hr)] at hr)
          rw [heq, csSup_singleton]
        · rw [Set.not_nonempty_iff_eq_empty.mp hempty, Real.sSup_empty]
      dsimp only
      rw [hsup0, sub_zero]
    · -- gap 2 <= 1 - 1/n
      have hmem : (1 / (n : ℝ)) ∈ {r : ℝ | ∃ (μ : ℂ) (v : AF44.Config n 2 → ℂ),
          v ≠ 0 ∧ Finset.sum Finset.univ v = 0 ∧
            Matrix.mulVec (AF44.patMat n 2 (family n)) v = μ • v ∧ r = ‖μ‖} := by
        refine ⟨(1 / (n : ℂ)), AF44.eigVec m, AF44.eigVec_ne_zero m hm, AF44.eigVec_sum_zero m, ?_, ?_⟩
        · rw [hfn]
          simpa [n, Nat.cast_pow] using AF44.bfGates_k2_eig m
        · simp [n]
      have hbdd : BddAbove {r : ℝ | ∃ (μ : ℂ) (v : AF44.Config n 2 → ℂ),
          v ≠ 0 ∧ Finset.sum Finset.univ v = 0 ∧
            Matrix.mulVec (AF44.patMat n 2 (family n)) v = μ • v ∧ r = ‖μ‖} := by
        refine ⟨1, ?_⟩
        rintro r ⟨μ, v, hv, _, heig, rfl⟩
        exact AF44.eig_norm_le_one (family n) μ v hv heig
      have hle : 1 / (n : ℝ) ≤ sSup {r : ℝ | ∃ (μ : ℂ) (v : AF44.Config n 2 → ℂ),
          v ≠ 0 ∧ Finset.sum Finset.univ v = 0 ∧
            Matrix.mulVec (AF44.patMat n 2 (family n)) v = μ • v ∧ r = ‖μ‖} :=
        le_csSup hbdd hmem
      dsimp only
      linarith
  rcases hspec with h1 | h2
  · have h4 := h1 (2 ^ (1 + 1)) 1 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    obtain ⟨hg1, hg2⟩ := hgap_diff 1 (le_refl 1)
    change (1 - sSup {r : ℝ | ∃ (μ : ℂ) (v : AF44.Config (2 ^ (1 + 1)) 1 → ℂ),
      v ≠ 0 ∧ Finset.sum Finset.univ v = 0 ∧
        Matrix.mulVec (AF44.patMat (2 ^ (1 + 1)) 1 (family (2 ^ (1 + 1)))) v = μ • v ∧ r = ‖μ‖}) =
      (1 - sSup {r : ℝ | ∃ (μ : ℂ) (v : AF44.Config (2 ^ (1 + 1)) 2 → ℂ),
      v ≠ 0 ∧ Finset.sum Finset.univ v = 0 ∧
        Matrix.mulVec (AF44.patMat (2 ^ (1 + 1)) 2 (family (2 ^ (1 + 1)))) v = μ • v ∧ r = ‖μ‖}) at h4
    dsimp only at hg1 hg2
    rw [hg1] at h4
    linarith
  · obtain ⟨C, decay, hC, hdecay, N, hN⟩ := h2 1 2 (by norm_num) (by norm_num)
    -- Pick m >= max 1 N such that 2^(m+1) > 2 * C / decay^2
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / decay ^ 2)
    let m := max (max 1 N) M
    have hm1 : 1 ≤ m := le_trans (le_max_left 1 N) (le_max_left _ _)
    have hmN : N ≤ m := le_trans (le_max_right 1 N) (le_max_left _ _)
    have hmM : M ≤ m := le_max_right _ _
    set n := 2 ^ (m + 1)
    have hn_ge_N : N ≤ n := le_trans hmN (le_trans (Nat.le_succ m) (Nat.le_of_lt Nat.lt_two_pow_self))
    have hn_ge_4 : 4 ≤ n := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hbound := hN n hn_ge_N (by omega) (by omega) (by omega)
    obtain ⟨hg1, hg2⟩ := hgap_diff m hm1
    have hdiff : 1 / (n : ℝ) ≤ |1 - (1 - sSup {r : ℝ | ∃ (μ : ℂ) (v : AF44.Config n 2 → ℂ),
        v ≠ 0 ∧ Finset.sum Finset.univ v = 0 ∧
          Matrix.mulVec (AF44.patMat n 2 (family n)) v = μ • v ∧ r = ‖μ‖})| := by
      have hpos : (0 : ℝ) < 1 / (n : ℝ) := by positivity
      have hle : 1 / (n : ℝ) ≤ 1 - (1 - sSup {r : ℝ | ∃ (μ : ℂ) (v : AF44.Config n 2 → ℂ),
          v ≠ 0 ∧ Finset.sum Finset.univ v = 0 ∧
            Matrix.mulVec (AF44.patMat n 2 (family n)) v = μ • v ∧ r = ‖μ‖}) := by linarith
      exact le_trans hle (le_abs_self _)
    change |(1 - sSup {r : ℝ | ∃ (μ : ℂ) (v : AF44.Config n 1 → ℂ),
      v ≠ 0 ∧ Finset.sum Finset.univ v = 0 ∧
        Matrix.mulVec (AF44.patMat n 1 (family n)) v = μ • v ∧ r = ‖μ‖}) -
      (1 - sSup {r : ℝ | ∃ (μ : ℂ) (v : AF44.Config n 2 → ℂ),
      v ≠ 0 ∧ Finset.sum Finset.univ v = 0 ∧
        Matrix.mulVec (AF44.patMat n 2 (family n)) v = μ • v ∧ r = ‖μ‖})| ≤ C * Real.exp (-(decay * (n : ℝ))) at hbound
    dsimp only at hg1 hg2
    rw [hg1] at hbound
    have h1n_le : 1 / (n : ℝ) ≤ C * Real.exp (-(decay * (n : ℝ))) := le_trans hdiff hbound
    -- Use exp(x) >= x^2 / 2 for x >= 0
    have hx : 0 ≤ decay * (n : ℝ) := by positivity
    have hexp : (decay * (n : ℝ)) ^ 2 / 2 ≤ Real.exp (decay * (n : ℝ)) := by
      have hsum := Real.sum_le_exp_of_nonneg hx 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum
      nlinarith
    have hexp_pos : 0 < Real.exp (decay * (n : ℝ)) := Real.exp_pos _
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmul : (1 / (n : ℝ)) * Real.exp (decay * (n : ℝ)) ≤ C := by
      have h := mul_le_mul_of_nonneg_right h1n_le (le_of_lt hexp_pos)
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
      exact h
    have hquad : decay ^ 2 * (n : ℝ) / 2 ≤ C := by
      have h1 : (1 / (n : ℝ)) * ((decay * (n : ℝ)) ^ 2 / 2) ≤ (1 / (n : ℝ)) * Real.exp (decay * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      have h2 : (1 / (n : ℝ)) * ((decay * (n : ℝ)) ^ 2 / 2) = decay ^ 2 * (n : ℝ) / 2 := by
        field_simp
      linarith
    have hn_gt_M : (M : ℝ) < (n : ℝ) := by
      have : M < n := lt_of_le_of_lt (le_trans hmM (Nat.le_succ m)) Nat.lt_two_pow_self
      exact_mod_cast this
    have hdecay2_pos : 0 < decay ^ 2 := by positivity
    have hcontra : 2 * C / decay ^ 2 < (n : ℝ) := lt_trans hM hn_gt_M
    have hcontra2 : 2 * C < (n : ℝ) * decay ^ 2 := by
      rwa [div_lt_iff₀ hdecay2_pos] at hcontra
    linarith
