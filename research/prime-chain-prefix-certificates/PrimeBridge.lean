import ExactPrefixCover

open PrimeChainCover

/-- A prime at the first possible replacement beyond the exceptional third
entry lets us rejoin every original continuation. -/
theorem equal_lengths_with_prime_bridge {n : ℕ} (hn : 1 < n)
    (third : (2*n+5).Prime) (bridge : (2*n+7).Prime) (t : ℕ) :
    length181437 (2*n+1) t ↔ length181437 (2*n) t := by
  apply cover_from_exceptional (by omega)
  have p5 : Nat.Prime 5 := by decide
  have p7 : Nat.Prime 7 := by decide
  have seed : Walk (2*n) 2 3 [5,7] := by
    simp only [Walk, Step, and_true]
    exact ⟨⟨by omega, p5, by omega, by omega⟩, by omega, p7, by omega, by omega⟩
  apply cover_next (by decide) [5,7] seed (by decide)
  intro q step
  obtain ⟨incQ, primeQ, upperQ, lowerQ⟩ := step
  have oddQ := primeQ.eq_two_or_odd.resolve_left (by omega)
  by_cases lastQ : q = 6*n+7
  · subst q
    apply cover_next (by decide) [5,7] seed (by decide)
    intro r stepR
    obtain ⟨incR, primeR, upperR, lowerR⟩ := stepR
    have oddR := primeR.eq_two_or_odd.resolve_left (by omega)
    have strictR : r ≠ 12*n+9 := by
      intro eq
      have dvd : 3 ∣ r := ⟨4*n+3, by omega⟩
      rcases primeR.eq_one_or_self_of_dvd 3 dvd with small | exactR <;> omega
    apply cover_here (by decide) [5, 2*n+7, 6*n+7, r] ?_ (by rfl) (by simp)
    simp only [Walk, Step, and_true]
    exact ⟨⟨by omega,p5,by omega,by omega⟩,
      ⟨by omega,bridge,by omega,by omega⟩,
      ⟨by omega,primeQ,by omega,by omega⟩,
      by omega,primeR,by omega,by omega⟩
  · apply cover_here (by decide) [5, 2*n+5, q] ?_ (by rfl) (by simp)
    simp only [Walk, Step, and_true]
    exact ⟨⟨by omega,p5,by omega,by omega⟩,
      ⟨by omega,third,by omega,by omega⟩,
      by omega,primeQ,by omega,by omega⟩

#print axioms equal_lengths_with_prime_bridge
