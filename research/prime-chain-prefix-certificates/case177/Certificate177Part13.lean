import Certificate177Part12

namespace PrimeChainCover

theorem cover_20_53923_60251 : Covered 354 20 53923 60251 := by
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

theorem cover_20_53923_60257 : Covered 354 20 53923 60257 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [66883, 66889, 66919, 66923, 66931, 66943])
    (prefixes := [
      [317, 337, 709, 1433, 2503, 3923, 5683, 7793, 10253, 13063, 16223, 19727, 23581, 27779, 32327, 37223, 42463, 48049, 53987, 60257],
      [317, 337, 709, 1433, 2503, 3923, 5683, 7793, 10253, 13063, 16223, 19727, 23581, 27779, 32327, 37223, 42463, 48049, 53987, 60257]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover_21_60257_66883
  · exact cover_21_60257_66889
  · exact cover_21_60257_66919
  · exact cover_21_60257_66923
  · exact cover_21_60257_66931
  · exact cover_21_60257_66943

theorem cover_20_53923_60259 : Covered 354 20 53923 60259 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [66889, 66919, 66923, 66931, 66943, 66947, 66949])
    (prefixes := [
      [317, 337, 709, 1433, 2503, 3923, 5683, 7793, 10253, 13063, 16223, 19727, 23581, 27779, 32327, 37223, 42463, 48049, 53987, 60259],
      [317, 337, 709, 1433, 2503, 3923, 5683, 7793, 10253, 13063, 16223, 19727, 23581, 27779, 32327, 37223, 42463, 48049, 53987, 60259]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover_21_60259_66889
  · exact cover_21_60259_66919
  · exact cover_21_60259_66923
  · exact cover_21_60259_66931
  · exact cover_21_60259_66943
  · exact cover_21_60259_66947
  · exact cover_21_60259_66949

theorem cover_20_53927_60251 : Covered 354 20 53927 60251 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [66919, 66923])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37117, 42373, 47981, 53939, 60251]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_21_60251_66919
  · exact cover_21_60251_66923

theorem cover_20_53927_60257 : Covered 354 20 53927 60257 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [66883, 66889, 66919, 66923, 66931])
    (prefixes := [
      [317, 337, 709, 1433, 2503, 3923, 5683, 7793, 10253, 13063, 16223, 19727, 23581, 27779, 32327, 37223, 42463, 48049, 53987, 60257],
      [317, 337, 709, 1433, 2503, 3923, 5683, 7793, 10253, 13063, 16223, 19727, 23581, 27779, 32327, 37223, 42463, 48049, 53987, 60257]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact cover_21_60257_66883
  · exact cover_21_60257_66889
  · exact cover_21_60257_66919
  · exact cover_21_60257_66923
  · exact cover_21_60257_66931

theorem cover_20_53927_60259 : Covered 354 20 53927 60259 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [66889, 66919, 66923, 66931, 66943])
    (prefixes := [
      [317, 337, 709, 1433, 2503, 3923, 5683, 7793, 10253, 13063, 16223, 19727, 23581, 27779, 32327, 37223, 42463, 48049, 53987, 60259],
      [317, 337, 709, 1433, 2503, 3923, 5683, 7793, 10253, 13063, 16223, 19727, 23581, 27779, 32327, 37223, 42463, 48049, 53987, 60259]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact cover_21_60259_66889
  · exact cover_21_60259_66919
  · exact cover_21_60259_66923
  · exact cover_21_60259_66931
  · exact cover_21_60259_66943

theorem cover_20_53939_60257 : Covered 354 20 53939 60257 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [66883, 66889, 66919, 66923])
    (prefixes := [
      [317, 337, 709, 1433, 2503, 3923, 5683, 7793, 10253, 13063, 16223, 19727, 23581, 27779, 32327, 37223, 42463, 48049, 53987, 60257],
      [317, 337, 709, 1433, 2503, 3923, 5683, 7793, 10253, 13063, 16223, 19727, 23581, 27779, 32327, 37223, 42463, 48049, 53987, 60257]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact cover_21_60257_66883
  · exact cover_21_60257_66889
  · exact cover_21_60257_66919
  · exact cover_21_60257_66923

theorem cover_20_53939_60259 : Covered 354 20 53939 60259 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [66889, 66919, 66923, 66931])
    (prefixes := [
      [317, 337, 709, 1433, 2503, 3923, 5683, 7793, 10253, 13063, 16223, 19727, 23581, 27779, 32327, 37223, 42463, 48049, 53987, 60259],
      [317, 337, 709, 1433, 2503, 3923, 5683, 7793, 10253, 13063, 16223, 19727, 23581, 27779, 32327, 37223, 42463, 48049, 53987, 60259]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact cover_21_60259_66889
  · exact cover_21_60259_66919
  · exact cover_21_60259_66923
  · exact cover_21_60259_66931

theorem cover_20_53939_60271 : Covered 354 20 53939 60271 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [66919, 66923, 66931, 66943, 66947, 66949])
    (prefixes := [
      [331, 509, 863, 1567, 2621, 4027, 5779, 7873, 10321, 13121, 16273, 19777, 23627, 27827, 32381, 37277, 42509, 48079, 54001, 60271],
      [331, 509, 863, 1567, 2621, 4027, 5779, 7873, 10321, 13121, 16273, 19777, 23627, 27827, 32381, 37277, 42509, 48079, 54001, 60271]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cover_21_60271_66919
  · exact cover_21_60271_66923
  · exact cover_21_60271_66931
  · exact cover_21_60271_66943
  · exact cover_21_60271_66947
  · exact cover_21_60271_66949

theorem cover_19_47777_53731 : Covered 354 19 47777 53731 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15923, 19429, 23279, 27481, 32029, 36931, 42181, 47779, 53731],
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15923, 19429, 23279, 27481, 32029, 36931, 42181, 47779, 53731],
      [73, 83, 443, 1153, 2213, 3623, 5381, 7489, 9949, 12763, 15923, 19429, 23279, 27481, 32029, 36931, 42181, 47779, 53731]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_19_47857_53813 : Covered 354 19 47857 53813 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [])
    (prefixes := [
      [199, 541, 1237, 2287, 3691, 5449, 7561, 10009, 12809, 15959, 19463, 23321, 27529, 32089, 36997, 42257, 47869, 53813],
      [199, 541, 1237, 2287, 3691, 5449, 7561, 10009, 12809, 15959, 19463, 23321, 27529, 32089, 36997, 42257, 47869, 53813]
    ]) (by decide +kernel) ?_
  intro z member
  simp at member

theorem cover_19_47857_53819 : Covered 354 19 47857 53819 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [60127, 60133])
    (prefixes := [
      [307, 661, 1367, 2423, 3833, 5591, 7691, 10141, 12941, 16087, 19583, 23431, 27631, 32173, 37057, 42293, 47881, 53819],
      [307, 661, 1367, 2423, 3833, 5591, 7691, 10141, 12941, 16087, 19583, 23431, 27631, 32173, 37057, 42293, 47881, 53819]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_20_53819_60127
  · exact cover_20_53819_60133

theorem cover_19_47933_53899 : Covered 354 19 47933 53899 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [60217])
    (prefixes := [
      [73, 79, 439, 1153, 2221, 3643, 5419, 7541, 10009, 12829, 15991, 19507, 23371, 27583, 32143, 37057, 42323, 47939, 53899],
      [73, 79, 439, 1153, 2221, 3643, 5419, 7541, 10009, 12829, 15991, 19507, 23371, 27583, 32143, 37057, 42323, 47939, 53899]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_20_53899_60217

theorem cover_19_47933_53917 : Covered 354 19 47933 53917 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [60223, 60251])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37123, 42373, 47969, 53917],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37123, 42373, 47969, 53917]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_20_53917_60223
  · exact cover_20_53917_60251

theorem cover_19_47939_53917 : Covered 354 19 47939 53917 := by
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

theorem cover_19_47939_53923 : Covered 354 19 47939 53923 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [60251, 60257, 60259])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37123, 42379, 47977, 53923],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12917, 16073, 19583, 23447, 27653, 32213, 37123, 42379, 47977, 53923]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact cover_20_53923_60251
  · exact cover_20_53923_60257
  · exact cover_20_53923_60259

end PrimeChainCover
