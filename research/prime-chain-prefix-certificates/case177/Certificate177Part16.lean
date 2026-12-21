import Certificate177Part15

namespace PrimeChainCover

theorem cover_16_32009_36913 : Covered 354 16 32009 36913 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [42157, 42169])
    (prefixes := [
      [353, 691, 1381, 2417, 3793, 5521, 7603, 10039, 12829, 15971, 19457, 23297, 27487, 32029, 36913],
      [353, 691, 1381, 2417, 3793, 5521, 7603, 10039, 12829, 15971, 19457, 23297, 27487, 32029, 36913],
      [353, 691, 1381, 2417, 3793, 5521, 7603, 10039, 12829, 15971, 19457, 23297, 27487, 32029, 36913]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_17_36913_42157
  · exact cover_17_36913_42169

theorem cover_16_32057_36973 : Covered 354 16 32057 36973 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [42239])
    (prefixes := [
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15923, 19433, 23297, 27509, 32069, 36973],
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15923, 19433, 23297, 27509, 32069, 36973]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_17_36973_42239

theorem cover_16_32057_36979 : Covered 354 16 32057 36979 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15923, 19433, 23297, 27509, 32069, 36979]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_16_32059_36973 : Covered 354 16 32059 36973 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [42239])
    (prefixes := [
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15923, 19433, 23297, 27509, 32069, 36973]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_17_36973_42239

theorem cover_16_32059_36979 : Covered 354 16 32059 36979 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15923, 19433, 23297, 27509, 32069, 36979]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_16_32083_36997 : Covered 354 16 32083 36997 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [199, 541, 1237, 2287, 3691, 5449, 7561, 10009, 12809, 15959, 19463, 23321, 27529, 32089, 36997],
      [199, 541, 1237, 2287, 3691, 5449, 7561, 10009, 12809, 15959, 19463, 23321, 27529, 32089, 36997]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_16_32083_37003 : Covered 354 16 32083 37003 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [211, 557, 1249, 2293, 3691, 5443, 7549, 10009, 12823, 15973, 19477, 23333, 27541, 32099, 37003],
      [211, 557, 1249, 2293, 3691, 5443, 7549, 10009, 12823, 15973, 19477, 23333, 27541, 32099, 37003]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_16_32089_37013 : Covered 354 16 32089 37013 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [42283])
    (prefixes := [
      [211, 557, 1249, 2293, 3691, 5443, 7549, 10009, 12823, 15973, 19477, 23333, 27539, 32099, 37013],
      [211, 557, 1249, 2293, 3691, 5443, 7549, 10009, 12823, 15973, 19477, 23333, 27539, 32099, 37013]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_17_37013_42283

theorem cover_16_32089_37019 : Covered 354 16 32089 37019 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [42299])
    (prefixes := [
      [127, 131, 487, 1193, 2251, 3659, 5413, 7517, 9973, 12781, 15937, 19447, 23311, 27529, 32099, 37019],
      [127, 131, 487, 1193, 2251, 3659, 5413, 7517, 9973, 12781, 15937, 19447, 23311, 27529, 32099, 37019]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_17_37019_42299

theorem cover_16_32089_37021 : Covered 354 16 32089 37021 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [42299, 42307])
    (prefixes := [
      [127, 131, 487, 1193, 2251, 3659, 5413, 7517, 9973, 12781, 15937, 19447, 23311, 27529, 32099, 37021],
      [127, 131, 487, 1193, 2251, 3659, 5413, 7517, 9973, 12781, 15937, 19447, 23311, 27529, 32099, 37021]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_17_37021_42299
  · exact cover_17_37021_42307

theorem cover_15_27431_31973 : Covered 354 15 27431 31973 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [199, 541, 1237, 2287, 3691, 5449, 7561, 10009, 12809, 15937, 19417, 23251, 27437, 31973],
      [199, 541, 1237, 2287, 3691, 5449, 7561, 10009, 12809, 15937, 19417, 23251, 27437, 31973]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_15_27431_31981 : Covered 354 15 27431 31981 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [229, 563, 1249, 2287, 3677, 5419, 7507, 9949, 12743, 15889, 19381, 23227, 27427, 31981],
      [229, 563, 1249, 2287, 3677, 5419, 7507, 9949, 12743, 15889, 19381, 23227, 27427, 31981]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_15_27457_32003 : Covered 354 15 27457 32003 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [36887, 36899, 36901])
    (prefixes := [
      [83, 97, 463, 1181, 2251, 3673, 5449, 7577, 10039, 12853, 16007, 19489, 23311, 27481, 32003],
      [83, 97, 463, 1181, 2251, 3673, 5449, 7577, 10039, 12853, 16007, 19489, 23311, 27481, 32003],
      [83, 97, 463, 1181, 2251, 3673, 5449, 7577, 10039, 12853, 16007, 19489, 23311, 27481, 32003]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact cover_16_32003_36887
  · exact cover_16_32003_36899
  · exact cover_16_32003_36901

theorem cover_15_27457_32009 : Covered 354 15 27457 32009 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [36899, 36901, 36913])
    (prefixes := [
      [353, 691, 1381, 2417, 3793, 5521, 7603, 10039, 12829, 15973, 19463, 23297, 27481, 32009],
      [353, 691, 1381, 2417, 3793, 5521, 7603, 10039, 12829, 15973, 19463, 23297, 27481, 32009],
      [353, 691, 1381, 2417, 3793, 5521, 7603, 10039, 12829, 15973, 19463, 23297, 27481, 32009]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact cover_16_32009_36899
  · exact cover_16_32009_36901
  · exact cover_16_32009_36913

theorem cover_15_27487_32051 : Covered 354 15 27487 32051 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [199, 383, 719, 1409, 2447, 3833, 5563, 7639, 10069, 12853, 15991, 19483, 23321, 27509, 32051],
      [199, 383, 719, 1409, 2447, 3833, 5563, 7639, 10069, 12853, 15991, 19483, 23321, 27509, 32051]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_15_27487_32057 : Covered 354 15 27487 32057 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [36973, 36979])
    (prefixes := [
      [199, 541, 1237, 2287, 3691, 5449, 7561, 10009, 12809, 15959, 19463, 23311, 27509, 32057],
      [199, 541, 1237, 2287, 3691, 5449, 7561, 10009, 12809, 15959, 19463, 23311, 27509, 32057]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_16_32057_36973
  · exact cover_16_32057_36979

end PrimeChainCover
