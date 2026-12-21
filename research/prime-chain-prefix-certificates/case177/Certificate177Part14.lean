import Certificate177Part13

namespace PrimeChainCover

theorem cover_19_47947_53891 : Covered 354 19 47947 53891 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [113, 131, 499, 1217, 2287, 3709, 5483, 7607, 10079, 12899, 16073, 19597, 23473, 27701, 32251, 37139, 42379, 47963, 53891],
      [113, 131, 499, 1217, 2287, 3709, 5483, 7607, 10079, 12899, 16073, 19597, 23473, 27701, 32251, 37139, 42379, 47963, 53891]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_19_47947_53897 : Covered 354 19 47947 53897 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [199, 379, 557, 739, 1069, 1753, 2777, 4153, 5881, 7963, 10399, 13187, 16319, 19801, 23633, 27809, 32323, 37189, 42409, 47977, 53897],
      [199, 379, 557, 739, 1069, 1753, 2777, 4153, 5881, 7963, 10399, 13187, 16319, 19801, 23633, 27809, 32323, 37189, 42409, 47977, 53897]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_19_47947_53899 : Covered 354 19 47947 53899 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [199, 379, 557, 739, 1069, 1753, 2777, 4153, 5881, 7963, 10399, 13187, 16319, 19801, 23633, 27809, 32323, 37189, 42409, 47981, 53899],
      [199, 379, 557, 739, 1069, 1753, 2777, 4153, 5881, 7963, 10399, 13187, 16319, 19801, 23633, 27809, 32323, 37189, 42409, 47981, 53899]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_19_47947_53917 : Covered 354 19 47947 53917 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [60223])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37123, 42373, 47969, 53917],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37123, 42373, 47969, 53917]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_20_53917_60223

theorem cover_19_47947_53923 : Covered 354 19 47947 53923 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [60251])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37123, 42379, 47977, 53923],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37123, 42379, 47977, 53923]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_20_53923_60251

theorem cover_19_47947_53927 : Covered 354 19 47947 53927 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [60251, 60257, 60259])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37123, 42379, 47981, 53927],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37123, 42379, 47981, 53927]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact cover_20_53927_60251
  · exact cover_20_53927_60257
  · exact cover_20_53927_60259

theorem cover_19_47947_53939 : Covered 354 19 47947 53939 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [60257, 60259, 60271])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37117, 42373, 47981, 53939],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37117, 42373, 47981, 53939]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact cover_20_53939_60257
  · exact cover_20_53939_60259
  · exact cover_20_53939_60271

theorem cover_18_42169_47777 : Covered 354 18 42169 47777 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [53731])
    (prefixes := [
      [199, 541, 1237, 2287, 3691, 5449, 7561, 10009, 12809, 15959, 19463, 23311, 27509, 32059, 36947, 42187, 47777],
      [199, 541, 1237, 2287, 3691, 5449, 7561, 10009, 12809, 15959, 19463, 23311, 27509, 32059, 36947, 42187, 47777],
      [199, 541, 1237, 2287, 3691, 5449, 7561, 10009, 12809, 15959, 19463, 23311, 27509, 32059, 36947, 42187, 47777]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_19_47777_53731

theorem cover_18_42169_47779 : Covered 354 18 42169 47779 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15923, 19429, 23279, 27481, 32029, 36931, 42181, 47779],
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15923, 19429, 23279, 27481, 32029, 36931, 42181, 47779],
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15923, 19429, 23279, 27481, 32029, 36931, 42181, 47779]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_18_42239_47857 : Covered 354 18 42239 47857 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [53813, 53819])
    (prefixes := [
      [211, 557, 1249, 2293, 3691, 5443, 7549, 10009, 12823, 15973, 19477, 23333, 27541, 32099, 37003, 42257, 47857],
      [211, 557, 1249, 2293, 3691, 5443, 7549, 10009, 12823, 15973, 19477, 23333, 27541, 32099, 37003, 42257, 47857]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_19_47857_53813
  · exact cover_19_47857_53819

theorem cover_18_42283_47903 : Covered 354 18 42283 47903 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [73, 79, 439, 1153, 2221, 3643, 5419, 7541, 10009, 12829, 15991, 19507, 23371, 27583, 32143, 37049, 42299, 47903],
      [73, 79, 439, 1153, 2221, 3643, 5419, 7541, 10009, 12829, 15991, 19507, 23371, 27583, 32143, 37049, 42299, 47903]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_18_42299_47917 : Covered 354 18 42299 47917 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [127, 131, 487, 1193, 2251, 3659, 5413, 7517, 9973, 12781, 15937, 19447, 23311, 27529, 32099, 37021, 42293, 47917],
      [127, 131, 487, 1193, 2251, 3659, 5413, 7517, 9973, 12781, 15937, 19447, 23311, 27529, 32099, 37021, 42293, 47917],
      [127, 131, 487, 1193, 2251, 3659, 5413, 7517, 9973, 12781, 15937, 19447, 23311, 27529, 32099, 37021, 42293, 47917]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_18_42299_47933 : Covered 354 18 42299 47933 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [53899, 53917])
    (prefixes := [
      [73, 79, 439, 1153, 2221, 3643, 5419, 7541, 10009, 12829, 15991, 19507, 23371, 27583, 32143, 37057, 42323, 47933],
      [73, 79, 439, 1153, 2221, 3643, 5419, 7541, 10009, 12829, 15991, 19507, 23371, 27583, 32143, 37057, 42323, 47933]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_19_47933_53899
  · exact cover_19_47933_53917

theorem cover_18_42307_47933 : Covered 354 18 42307 47933 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [53899])
    (prefixes := [
      [73, 79, 439, 1153, 2221, 3643, 5419, 7541, 10009, 12829, 15991, 19507, 23371, 27583, 32143, 37057, 42323, 47933],
      [73, 79, 439, 1153, 2221, 3643, 5419, 7541, 10009, 12829, 15991, 19507, 23371, 27583, 32143, 37057, 42323, 47933]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_19_47933_53899

theorem cover_18_42307_47939 : Covered 354 18 42307 47939 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [53917, 53923])
    (prefixes := [
      [73, 79, 439, 1153, 2221, 3643, 5419, 7541, 10009, 12829, 15991, 19507, 23371, 27583, 32143, 37057, 42323, 47939],
      [73, 79, 439, 1153, 2221, 3643, 5419, 7541, 10009, 12829, 15991, 19507, 23371, 27583, 32143, 37057, 42323, 47939]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_19_47939_53917
  · exact cover_19_47939_53923

theorem cover_18_42307_47947 : Covered 354 18 42307 47947 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [53891, 53897, 53899, 53917, 53923, 53927, 53939])
    (prefixes := [
      [307, 661, 1367, 2423, 3833, 5591, 7699, 10159, 12973, 16141, 19661, 23509, 27701, 32237, 37123, 42359, 47947],
      [307, 661, 1367, 2423, 3833, 5591, 7699, 10159, 12973, 16141, 19661, 23509, 27701, 32237, 37123, 42359, 47947]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover_19_47947_53891
  · exact cover_19_47947_53897
  · exact cover_19_47947_53899
  · exact cover_19_47947_53917
  · exact cover_19_47947_53923
  · exact cover_19_47947_53927
  · exact cover_19_47947_53939

end PrimeChainCover
