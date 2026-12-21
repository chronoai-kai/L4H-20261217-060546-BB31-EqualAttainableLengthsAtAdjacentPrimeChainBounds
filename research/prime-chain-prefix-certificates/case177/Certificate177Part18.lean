import Certificate177Part17

namespace PrimeChainCover

theorem cover_12_15877_19373 : Covered 354 12 15877 19373 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [193, 199, 557, 1259, 2311, 3709, 5449, 7541, 9973, 12757, 15889, 19373],
      [193, 199, 557, 1259, 2311, 3709, 5449, 7541, 9973, 12757, 15889, 19373]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_12_15877_19379 : Covered 354 12 15877 19379 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [23227])
    (prefixes := [
      [193, 199, 557, 1259, 2311, 3709, 5449, 7537, 9973, 12763, 15901, 19379],
      [193, 199, 557, 1259, 2311, 3709, 5449, 7537, 9973, 12763, 15901, 19379]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_13_19379_23227

theorem cover_12_15877_19381 : Covered 354 12 15877 19381 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [229, 563, 1249, 2287, 3677, 5419, 7507, 9949, 12743, 15889, 19381],
      [229, 563, 1249, 2287, 3677, 5419, 7507, 9949, 12743, 15889, 19381]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_12_15877_19387 : Covered 354 12 15877 19387 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [23251])
    (prefixes := [
      [193, 199, 557, 1259, 2311, 3709, 5449, 7537, 9973, 12763, 15901, 19387],
      [193, 199, 557, 1259, 2311, 3709, 5449, 7537, 9973, 12763, 15901, 19387]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_13_19387_23251

theorem cover_12_15877_19391 : Covered 354 12 15877 19391 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [23251])
    (prefixes := [
      [193, 199, 557, 1259, 2311, 3709, 5449, 7537, 9973, 12763, 15907, 19391],
      [193, 199, 557, 1259, 2311, 3709, 5449, 7537, 9973, 12763, 15907, 19391]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_13_19391_23251

theorem cover_12_15877_19403 : Covered 354 12 15877 19403 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [23269, 23279])
    (prefixes := [
      [193, 199, 557, 1259, 2311, 3709, 5449, 7537, 9973, 12763, 15907, 19403],
      [193, 199, 557, 1259, 2311, 3709, 5449, 7537, 9973, 12763, 15907, 19403]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_13_19403_23269
  · exact cover_13_19403_23279

theorem cover_11_12697_15859 : Covered 354 11 12697 15859 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [19373])
    (prefixes := [
      [307, 487, 787, 1439, 2441, 3797, 5503, 7561, 9973, 12739, 15859],
      [307, 487, 787, 1439, 2441, 3797, 5503, 7561, 9973, 12739, 15859]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_12_15859_19373

theorem cover_11_12703_15877 : Covered 354 11 12703 15877 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [19373, 19379, 19381, 19387, 19391, 19403])
    (prefixes := [
      [193, 199, 557, 1259, 2311, 3709, 5449, 7537, 9973, 12763, 15877],
      [193, 199, 557, 1259, 2311, 3709, 5449, 7537, 9973, 12763, 15877]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover_12_15877_19373
  · exact cover_12_15877_19379
  · exact cover_12_15877_19381
  · exact cover_12_15877_19387
  · exact cover_12_15877_19391
  · exact cover_12_15877_19403

theorem cover_10_9883_12689 : Covered 354 10 9883 12689 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [233, 571, 1259, 2297, 3673, 5399, 7477, 9907, 12689],
      [233, 571, 1259, 2297, 3673, 5399, 7477, 9907, 12689]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_10_9883_12697 : Covered 354 10 9883 12697 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [15859])
    (prefixes := [
      [283, 607, 1283, 2311, 3691, 5419, 7499, 9923, 12697],
      [283, 607, 1283, 2311, 3691, 5419, 7499, 9923, 12697]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_11_12697_15859

theorem cover_10_9883_12703 : Covered 354 10 9883 12703 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [15877])
    (prefixes := [
      [47, 53, 409, 1117, 2179, 3593, 5351, 7451, 9901, 12703],
      [47, 53, 409, 1117, 2179, 3593, 5351, 7451, 9901, 12703]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_11_12703_15877

theorem cover_9_7417_9871 : Covered 354 9 7417 9871 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [53, 397, 1093, 2143, 3547, 5303, 7411, 9871],
      [229, 409, 587, 769, 947, 1129, 1327, 1511, 1699, 1879, 2063, 2243, 2423, 2609, 2791, 2971, 3169, 3347, 3529, 3709, 3889, 4079, 4261, 4441, 4621, 4973, 5669, 6719, 8123, 9871],
      [53, 397, 1093, 2143, 3547, 5303, 7411, 9871],
      [229, 409, 587, 769, 947, 1129, 1327, 1511, 1699, 1879, 2063, 2243, 2423, 2609, 2791, 2971, 3169, 3347, 3529, 3709, 3889, 4079, 4261, 4441, 4621, 4973, 5669, 6719, 8123, 9871],
      [53, 397, 1093, 2143, 3547, 5303, 7411, 9871],
      [229, 409, 587, 769, 947, 1129, 1327, 1511, 1699, 1879, 2063, 2243, 2423, 2609, 2791, 2971, 3169, 3347, 3529, 3709, 3889, 4079, 4261, 4441, 4621, 4973, 5669, 6719, 8123, 9871]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_9_7417_9883 : Covered 354 9 7417 9883 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [12689, 12697, 12703])
    (prefixes := [
      [89, 433, 1129, 2179, 3583, 5333, 7433, 9883],
      [89, 433, 1129, 2179, 3583, 5333, 7433, 9883]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact cover_10_9883_12689
  · exact cover_10_9883_12697
  · exact cover_10_9883_12703

theorem cover_8_5303_7417 : Covered 354 8 5303 7417 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [9871, 9883])
    (prefixes := [
      [89, 433, 1129, 2179, 3583, 5323, 7417],
      [89, 433, 1129, 2179, 3583, 5323, 7417]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_9_7417_9871
  · exact cover_9_7417_9883

theorem cover_8_5309_7417 : Covered 354 8 5309 7417 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [9871])
    (prefixes := [
      [89, 433, 1129, 2179, 3583, 5323, 7417]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_9_7417_9871

theorem cover_7_3527_5279 : Covered 354 7 3527 5279 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [103, 433, 1117, 2153, 3541, 5279]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

end PrimeChainCover
