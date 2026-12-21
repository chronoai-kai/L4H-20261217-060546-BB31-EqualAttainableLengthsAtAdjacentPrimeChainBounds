import Certificate177Part11

namespace PrimeChainCover

theorem cover_21_60259_66923 : Covered 354 21 60259 66923 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [73939])
    (prefixes := [
      [241, 421, 607, 787, 967, 1283, 1951, 2971, 4339, 6053, 8117, 10531, 13297, 16417, 19891, 23719, 27883, 32401, 37273, 42499, 48079, 54013, 60293, 66923],
      [241, 421, 607, 787, 967, 1283, 1951, 2971, 4339, 6053, 8117, 10531, 13297, 16417, 19891, 23719, 27883, 32401, 37273, 42499, 48079, 54013, 60293, 66923]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_22_66923_73939

theorem cover_21_60259_66931 : Covered 354 21 60259 66931 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [73939, 73943, 73951])
    (prefixes := [
      [293, 317, 691, 1409, 2477, 3889, 5647, 7759, 10223, 13037, 16193, 19699, 23549, 27751, 32303, 37201, 42451, 48049, 54001, 60293, 66931],
      [293, 317, 691, 1409, 2477, 3889, 5647, 7759, 10223, 13037, 16193, 19699, 23549, 27751, 32303, 37201, 42451, 48049, 54001, 60293, 66931]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact cover_22_66931_73939
  · exact cover_22_66931_73943
  · exact cover_22_66931_73951

theorem cover_21_60259_66943 : Covered 354 21 60259 66943 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [73939, 73943, 73951, 73961, 73973])
    (prefixes := [
      [337, 523, 557, 937, 1669, 2753, 4177, 5953, 8069, 10531, 13339, 16477, 19949, 23773, 27947, 32467, 37337, 42557, 48131, 54059, 60331, 66943],
      [337, 523, 557, 937, 1669, 2753, 4177, 5953, 8069, 10531, 13339, 16477, 19949, 23773, 27947, 32467, 37337, 42557, 48131, 54059, 60331, 66943]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact cover_22_66943_73939
  · exact cover_22_66943_73943
  · exact cover_22_66943_73951
  · exact cover_22_66943_73961
  · exact cover_22_66943_73973

theorem cover_21_60259_66947 : Covered 354 21 60259 66947 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [73939, 73943, 73951, 73961, 73973])
    (prefixes := [
      [337, 523, 557, 937, 1669, 2753, 4177, 5953, 8069, 10531, 13339, 16477, 19949, 23773, 27947, 32467, 37337, 42557, 48131, 54059, 60337, 66947],
      [337, 523, 557, 937, 1669, 2753, 4177, 5953, 8069, 10531, 13339, 16477, 19949, 23773, 27947, 32467, 37337, 42557, 48131, 54059, 60337, 66947]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact cover_22_66947_73939
  · exact cover_22_66947_73943
  · exact cover_22_66947_73951
  · exact cover_22_66947_73961
  · exact cover_22_66947_73973

theorem cover_21_60259_66949 : Covered 354 21 60259 66949 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [73939, 73943, 73951, 73961, 73973])
    (prefixes := [
      [271, 449, 631, 811, 991, 1171, 1489, 2161, 3187, 4567, 6301, 8377, 10799, 13567, 16673, 20129, 23929, 28081, 32587, 37447, 42649, 48193, 54091, 60343, 66949],
      [271, 449, 631, 811, 991, 1171, 1489, 2161, 3187, 4567, 6301, 8377, 10799, 13567, 16673, 20129, 23929, 28081, 32587, 37447, 42649, 48193, 54091, 60343, 66949]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact cover_22_66949_73939
  · exact cover_22_66949_73943
  · exact cover_22_66949_73951
  · exact cover_22_66949_73961
  · exact cover_22_66949_73973

theorem cover_21_60271_66919 : Covered 354 21 60271 66919 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [73907])
    (prefixes := [
      [241, 421, 607, 787, 967, 1283, 1951, 2971, 4339, 6053, 8117, 10531, 13297, 16417, 19891, 23719, 27883, 32401, 37273, 42499, 48079, 54013, 60293, 66919],
      [241, 421, 607, 787, 967, 1283, 1951, 2971, 4339, 6053, 8117, 10531, 13297, 16417, 19891, 23719, 27883, 32401, 37273, 42499, 48079, 54013, 60293, 66919]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_22_66919_73907

theorem cover_21_60271_66923 : Covered 354 21 60271 66923 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [241, 421, 607, 787, 967, 1283, 1951, 2971, 4339, 6053, 8117, 10531, 13297, 16417, 19891, 23719, 27883, 32401, 37273, 42499, 48079, 54013, 60293, 66923],
      [241, 421, 607, 787, 967, 1283, 1951, 2971, 4339, 6053, 8117, 10531, 13297, 16417, 19891, 23719, 27883, 32401, 37273, 42499, 48079, 54013, 60293, 66923]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_21_60271_66931 : Covered 354 21 60271 66931 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [73939, 73943])
    (prefixes := [
      [293, 317, 691, 1409, 2477, 3889, 5647, 7759, 10223, 13037, 16193, 19699, 23549, 27751, 32303, 37201, 42451, 48049, 54001, 60293, 66931],
      [293, 317, 691, 1409, 2477, 3889, 5647, 7759, 10223, 13037, 16193, 19699, 23549, 27751, 32303, 37201, 42451, 48049, 54001, 60293, 66931]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_22_66931_73939
  · exact cover_22_66931_73943

theorem cover_21_60271_66943 : Covered 354 21 60271 66943 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [73939, 73943, 73951, 73961])
    (prefixes := [
      [337, 523, 557, 937, 1669, 2753, 4177, 5953, 8069, 10531, 13339, 16477, 19949, 23773, 27947, 32467, 37337, 42557, 48131, 54059, 60331, 66943],
      [337, 523, 557, 937, 1669, 2753, 4177, 5953, 8069, 10531, 13339, 16477, 19949, 23773, 27947, 32467, 37337, 42557, 48131, 54059, 60331, 66943]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact cover_22_66943_73939
  · exact cover_22_66943_73943
  · exact cover_22_66943_73951
  · exact cover_22_66943_73961

theorem cover_21_60271_66947 : Covered 354 21 60271 66947 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [73939, 73943, 73951, 73961, 73973])
    (prefixes := [
      [337, 523, 557, 937, 1669, 2753, 4177, 5953, 8069, 10531, 13339, 16477, 19949, 23773, 27947, 32467, 37337, 42557, 48131, 54059, 60337, 66947],
      [337, 523, 557, 937, 1669, 2753, 4177, 5953, 8069, 10531, 13339, 16477, 19949, 23773, 27947, 32467, 37337, 42557, 48131, 54059, 60337, 66947]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact cover_22_66947_73939
  · exact cover_22_66947_73943
  · exact cover_22_66947_73951
  · exact cover_22_66947_73961
  · exact cover_22_66947_73973

theorem cover_21_60271_66949 : Covered 354 21 60271 66949 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [73939, 73943, 73951, 73961, 73973])
    (prefixes := [
      [271, 449, 631, 811, 991, 1171, 1489, 2161, 3187, 4567, 6301, 8377, 10799, 13567, 16673, 20129, 23929, 28081, 32587, 37447, 42649, 48193, 54091, 60343, 66949],
      [271, 449, 631, 811, 991, 1171, 1489, 2161, 3187, 4567, 6301, 8377, 10799, 13567, 16673, 20129, 23929, 28081, 32587, 37447, 42649, 48193, 54091, 60343, 66949]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact cover_22_66949_73939
  · exact cover_22_66949_73943
  · exact cover_22_66949_73951
  · exact cover_22_66949_73961
  · exact cover_22_66949_73973

theorem cover_20_53819_60127 : Covered 354 20 53819 60127 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [73, 79, 439, 1153, 2221, 3643, 5419, 7541, 10009, 12829, 15991, 19507, 23371, 27583, 32143, 37039, 42283, 47881, 53831, 60127],
      [73, 79, 439, 1153, 2221, 3643, 5419, 7541, 10009, 12829, 15991, 19507, 23371, 27583, 32143, 37039, 42283, 47881, 53831, 60127]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_20_53819_60133 : Covered 354 20 53819 60133 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [66791, 66797])
    (prefixes := [
      [337, 523, 709, 1039, 1723, 2753, 4129, 5857, 7937, 10369, 13147, 16273, 19751, 23567, 27737, 32261, 37139, 42359, 47933, 53857, 60133],
      [337, 523, 709, 1039, 1723, 2753, 4129, 5857, 7937, 10369, 13147, 16273, 19751, 23567, 27737, 32261, 37139, 42359, 47933, 53857, 60133]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_21_60133_66791
  · exact cover_21_60133_66797

theorem cover_20_53899_60217 : Covered 354 20 53899 60217 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [127, 131, 487, 1193, 2251, 3659, 5413, 7517, 9973, 12781, 15937, 19447, 23311, 27529, 32099, 37021, 42293, 47917, 53891, 60217],
      [127, 131, 487, 1193, 2251, 3659, 5413, 7517, 9973, 12781, 15937, 19447, 23311, 27529, 32099, 37021, 42293, 47917, 53891, 60217]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_20_53917_60223 : Covered 354 20 53917 60223 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [66883])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37123, 42379, 47977, 53923, 60223],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37123, 42379, 47977, 53923, 60223],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37123, 42379, 47977, 53923, 60223]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_21_60223_66883

theorem cover_20_53917_60251 : Covered 354 20 53917 60251 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [66919, 66923, 66931])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37117, 42373, 47981, 53939, 60251],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37117, 42373, 47981, 53939, 60251]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact cover_21_60251_66919
  · exact cover_21_60251_66923
  · exact cover_21_60251_66931

end PrimeChainCover
