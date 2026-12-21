import Certificate177Part18

namespace PrimeChainCover

theorem cover_7_3539_5297 : Covered 354 7 3539 5297 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [53, 397, 1093, 2143, 3547, 5297]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_7_3539_5303 : Covered 354 7 3539 5303 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [7417])
    (prefixes := [
      [53, 397, 1093, 2143, 3547, 5303]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_8_5303_7417

theorem cover_7_3541_5303 : Covered 354 7 3541 5303 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [7417])
    (prefixes := [
      [53, 397, 1093, 2143, 3547, 5303]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_8_5303_7417

theorem cover_7_3547_5309 : Covered 354 7 3547 5309 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [7417])
    (prefixes := [
      [79, 421, 1117, 2161, 3559, 5309]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_8_5309_7417

theorem cover_6_2129_3527 : Covered 354 6 2129 3527 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [5279])
    (prefixes := [
      [61, 397, 1087, 2131, 3527]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_7_3527_5279

theorem cover_6_2129_3529 : Covered 354 6 2129 3529 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [61, 397, 1087, 2131, 3529]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_6_2129_3533 : Covered 354 6 2129 3533 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [61, 401, 1093, 2137, 3533]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_6_2129_3539 : Covered 354 6 2129 3539 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [5297, 5303])
    (prefixes := [
      [59, 401, 1097, 2143, 3539]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_7_3539_5297
  · exact cover_7_3539_5303

theorem cover_6_2129_3541 : Covered 354 6 2129 3541 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [5303])
    (prefixes := [
      [43, 389, 1087, 2137, 3541]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_7_3541_5303

theorem cover_6_2131_3533 : Covered 354 6 2131 3533 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [61, 401, 1093, 2137, 3533]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_6_2131_3539 : Covered 354 6 2131 3539 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [5297])
    (prefixes := [
      [59, 401, 1097, 2143, 3539]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_7_3539_5297

theorem cover_6_2131_3541 : Covered 354 6 2131 3541 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [5303])
    (prefixes := [
      [43, 389, 1087, 2137, 3541]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_7_3541_5303

theorem cover_6_2131_3547 : Covered 354 6 2131 3547 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [5309])
    (prefixes := [
      [53, 397, 1093, 2143, 3547]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_7_3547_5309

theorem cover_5_1069_2129 : Covered 354 5 1069 2129 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [3527, 3529, 3533, 3539, 3541])
    (prefixes := [
      [79, 409, 1093, 2129]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact cover_6_2129_3527
  · exact cover_6_2129_3529
  · exact cover_6_2129_3533
  · exact cover_6_2129_3539
  · exact cover_6_2129_3541

theorem cover_5_1069_2131 : Covered 354 5 1069 2131 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [3533, 3539, 3541, 3547])
    (prefixes := [
      [61, 397, 1087, 2131]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact cover_6_2131_3533
  · exact cover_6_2131_3539
  · exact cover_6_2131_3541
  · exact cover_6_2131_3547

theorem cover_4_359_1069 : Covered 354 4 359 1069 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [2129, 2131])
    (prefixes := [
      [43, 379, 1069]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_5_1069_2129
  · exact cover_5_1069_2131

end PrimeChainCover
