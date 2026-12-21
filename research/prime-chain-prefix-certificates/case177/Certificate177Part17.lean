import Certificate177Part16

namespace PrimeChainCover

theorem cover_15_27487_32059 : Covered 354 15 27487 32059 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [36973, 36979])
    (prefixes := [
      [199, 541, 1237, 2287, 3691, 5449, 7561, 10009, 12809, 15959, 19463, 23311, 27509, 32059],
      [199, 541, 1237, 2287, 3691, 5449, 7561, 10009, 12809, 15959, 19463, 23311, 27509, 32059]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_16_32059_36973
  · exact cover_16_32059_36979

theorem cover_15_27509_32083 : Covered 354 15 27509 32083 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [36997, 37003])
    (prefixes := [
      [173, 181, 541, 1249, 2311, 3727, 5483, 7591, 10039, 12841, 15991, 19489, 23339, 27541, 32083],
      [173, 181, 541, 1249, 2311, 3727, 5483, 7591, 10039, 12841, 15991, 19489, 23339, 27541, 32083]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_16_32083_36997
  · exact cover_16_32083_37003

theorem cover_15_27509_32089 : Covered 354 15 27509 32089 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [37013, 37019, 37021])
    (prefixes := [
      [199, 541, 1237, 2287, 3691, 5449, 7561, 10009, 12809, 15959, 19463, 23321, 27529, 32089],
      [199, 541, 1237, 2287, 3691, 5449, 7561, 10009, 12809, 15959, 19463, 23321, 27529, 32089]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact cover_16_32089_37013
  · exact cover_16_32089_37019
  · exact cover_16_32089_37021

theorem cover_14_23227_27431 : Covered 354 14 23227 27431 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [31973, 31981])
    (prefixes := [
      [283, 619, 1307, 2347, 3739, 5483, 7573, 10009, 12799, 15937, 19423, 23251, 27431],
      [283, 619, 1307, 2347, 3739, 5483, 7573, 10009, 12799, 15937, 19423, 23251, 27431]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_15_27431_31973
  · exact cover_15_27431_31981

theorem cover_14_23251_27457 : Covered 354 14 23251 27457 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [32003, 32009])
    (prefixes := [
      [103, 457, 1163, 2221, 3631, 5393, 7507, 9973, 12791, 15937, 19433, 23269, 27457],
      [103, 457, 1163, 2221, 3631, 5393, 7507, 9973, 12791, 15937, 19433, 23269, 27457],
      [103, 457, 1163, 2221, 3631, 5393, 7507, 9973, 12791, 15937, 19433, 23269, 27457]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_15_27457_32003
  · exact cover_15_27457_32009

theorem cover_14_23269_27479 : Covered 354 14 23269 27479 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [103, 457, 1163, 2221, 3631, 5393, 7507, 9973, 12791, 15937, 19433, 23279, 27479],
      [103, 457, 1163, 2221, 3631, 5393, 7507, 9973, 12791, 15937, 19433, 23279, 27479]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_14_23269_27481 : Covered 354 14 23269 27481 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15923, 19429, 23279, 27481],
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15923, 19429, 23279, 27481]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_14_23269_27487 : Covered 354 14 23269 27487 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [32051, 32057, 32059])
    (prefixes := [
      [353, 691, 1381, 2417, 3793, 5521, 7603, 10039, 12829, 15971, 19457, 23297, 27487],
      [353, 691, 1381, 2417, 3793, 5521, 7603, 10039, 12829, 15971, 19457, 23297, 27487]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact cover_15_27487_32051
  · exact cover_15_27487_32057
  · exact cover_15_27487_32059

theorem cover_14_23279_27509 : Covered 354 14 23279 27509 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [32083, 32089])
    (prefixes := [
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15919, 19429, 23293, 27509],
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15919, 19429, 23293, 27509]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_15_27509_32083
  · exact cover_15_27509_32089

theorem cover_13_19373_23227 : Covered 354 13 19373 23227 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [27431])
    (prefixes := [
      [229, 563, 1249, 2287, 3677, 5419, 7507, 9949, 12743, 15889, 19381, 23227],
      [229, 563, 1249, 2287, 3677, 5419, 7507, 9949, 12743, 15889, 19381, 23227]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_14_23227_27431

theorem cover_13_19379_23227 : Covered 354 13 19379 23227 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [229, 563, 1249, 2287, 3677, 5419, 7507, 9949, 12743, 15889, 19381, 23227],
      [229, 563, 1249, 2287, 3677, 5419, 7507, 9949, 12743, 15889, 19381, 23227]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_13_19387_23251 : Covered 354 13 19387 23251 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [27457])
    (prefixes := [
      [193, 199, 557, 1259, 2311, 3709, 5449, 7537, 9973, 12763, 15907, 19403, 23251],
      [193, 199, 557, 1259, 2311, 3709, 5449, 7537, 9973, 12763, 15907, 19403, 23251]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_14_23251_27457

theorem cover_13_19391_23251 : Covered 354 13 19391 23251 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [27457])
    (prefixes := [
      [193, 199, 557, 1259, 2311, 3709, 5449, 7537, 9973, 12763, 15907, 19403, 23251],
      [193, 199, 557, 1259, 2311, 3709, 5449, 7537, 9973, 12763, 15907, 19403, 23251]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_14_23251_27457

theorem cover_13_19403_23269 : Covered 354 13 19403 23269 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [27479, 27481, 27487])
    (prefixes := [
      [103, 457, 1163, 2221, 3631, 5393, 7507, 9973, 12791, 15937, 19433, 23269],
      [103, 457, 1163, 2221, 3631, 5393, 7507, 9973, 12791, 15937, 19433, 23269]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact cover_14_23269_27479
  · exact cover_14_23269_27481
  · exact cover_14_23269_27487

theorem cover_13_19403_23279 : Covered 354 13 19403 23279 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [27509])
    (prefixes := [
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15919, 19423, 23279],
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15919, 19423, 23279]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_14_23279_27509

theorem cover_12_15859_19373 : Covered 354 12 15859 19373 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [23227])
    (prefixes := [
      [193, 199, 557, 1259, 2311, 3709, 5449, 7541, 9973, 12757, 15889, 19373],
      [193, 199, 557, 1259, 2311, 3709, 5449, 7541, 9973, 12757, 15889, 19373]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_13_19373_23227

end PrimeChainCover
