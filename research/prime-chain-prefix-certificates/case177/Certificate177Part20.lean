import Certificate177Part19

namespace PrimeChainCover

theorem cover_3_3_359 : Covered 354 3 3 359 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [1069])
    (prefixes := [
      [7, 359]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_4_359_1069

end PrimeChainCover
