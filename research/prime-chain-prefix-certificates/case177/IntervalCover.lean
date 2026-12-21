import ExactPrefixCover

namespace PrimeChainCover

def canFollow (B x y z : ℕ) : Bool :=
  decide (y < z ∧ z + x ≤ 2 * y + B ∧ 2 * y ≤ z + x + B)

def checkedPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (n.minFac == n)

theorem checkedPrime_sound (n : ℕ) (yes : checkedPrime n = true) : n.Prime := by
  obtain ⟨large, fac⟩ := Bool.and_eq_true_iff.mp yes
  exact Nat.prime_def_minFac.mpr ⟨of_decide_eq_true large, beq_iff_eq.mp fac⟩

def checkedPrefix (certPrime : ℕ → Bool) (B depth y : ℕ) (path : List ℕ) : Bool :=
  checkWalk certPrime B 2 3 path &&
    decide ((endpoint 2 3 path).2 = y ∧ depth ≤ path.length + 2)

def checkIntervalRow (certPrime : ℕ → Bool)
    (B depth x y : ℕ) (pending : List ℕ) (prefixes : List (List ℕ)) : Bool :=
  prefixes.all (checkedPrefix certPrime B depth y) &&
    (successors B x y).all fun z =>
      pending.contains z ||
        prefixes.any (fun path => canFollow B (endpoint 2 3 path).1 y z)

private theorem walk_snoc {B x y z : ℕ} {path : List ℕ} (walk : Walk B x y path)
    (step : Step B (endpoint x y path).1 (endpoint x y path).2 z) :
    Walk B x y (path ++ [z]) := by
  induction path generalizing x y with
  | nil => exact ⟨step, trivial⟩
  | cons first rest ih => exact ⟨walk.1, ih walk.2 step⟩

theorem cover_of_interval_row {certPrime : ℕ → Bool}
    (prime : ∀ z, certPrime z = true → z.Prime)
    {B depth x y : ℕ} {pending : List ℕ} {prefixes : List (List ℕ)}
    (depthMin : 2 ≤ depth) (seed : List ℕ) (walk : Walk B 2 3 seed)
    (length : depth ≤ seed.length + 2)
    (checked : checkIntervalRow certPrime B depth x y pending prefixes = true)
    (deeper : ∀ z ∈ pending, Covered B (depth+1) y z) : Covered B depth x y := by
  obtain ⟨validated, complete⟩ := Bool.and_eq_true_iff.mp checked
  apply cover_next depthMin seed walk length
  intro z step
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp complete z (mem_successors step)) with pendingZ | repair
  · exact deeper z (List.contains_iff_mem.mp pendingZ)
  · obtain ⟨replacement, member, compatible⟩ := List.any_eq_true.mp repair
    obtain ⟨checkedWalk, evidence⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp validated _ member)
    obtain ⟨endpointY, sufficient⟩ := of_decide_eq_true evidence
    obtain ⟨inc, upper, lower⟩ := of_decide_eq_true compatible
    have step : Step B (endpoint 2 3 replacement).1 (endpoint 2 3 replacement).2 z := by
      rw [endpointY]
      exact ⟨inc, step.2.1, upper, lower⟩
    have addLast := walk_snoc (walk_of_check prime checkedWalk) step
    apply cover_here (by omega) (replacement ++ [z]) addLast
    · simpa [endpoint, List.foldl_append] using endpointY
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega

end PrimeChainCover
