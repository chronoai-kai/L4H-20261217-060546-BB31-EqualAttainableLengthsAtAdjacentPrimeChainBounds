import Certificate177Part09

namespace PrimeChainCover

theorem cover_22_66931_73943 : Covered 354 22 66931 73943 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [81283, 81293, 81299, 81307])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73943],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73943],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73943]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact cover_23_73943_81283
  · exact cover_23_73943_81293
  · exact cover_23_73943_81299
  · exact cover_23_73943_81307

theorem cover_22_66931_73951 : Covered 354 22 66931 73951 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [81299, 81307])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73951],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73951],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73951],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73951]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_23_73951_81299
  · exact cover_23_73951_81307

theorem cover_22_66931_73961 : Covered 354 22 66931 73961 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [81307, 81331, 81343])
    (prefixes := [
      [283, 467, 821, 1523, 2579, 3989, 5749, 7853, 10303, 13099, 16249, 19753, 23609, 27817, 32371, 37277, 42533, 48121, 54059, 60343, 66977, 73961],
      [283, 467, 821, 1523, 2579, 3989, 5749, 7853, 10303, 13099, 16249, 19753, 23609, 27817, 32371, 37277, 42533, 48121, 54059, 60343, 66977, 73961],
      [283, 467, 821, 1523, 2579, 3989, 5749, 7853, 10303, 13099, 16249, 19753, 23609, 27817, 32371, 37277, 42533, 48121, 54059, 60343, 66977, 73961],
      [283, 467, 821, 1523, 2579, 3989, 5749, 7853, 10303, 13099, 16249, 19753, 23609, 27817, 32371, 37277, 42533, 48121, 54059, 60343, 66977, 73961]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl
  · exact cover_23_73961_81307
  · exact cover_23_73961_81331
  · exact cover_23_73961_81343

theorem cover_22_66943_73939 : Covered 354 22 66943 73939 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [81281, 81283])
    (prefixes := [
      [317, 499, 677, 859, 1039, 1361, 2029, 3049, 4423, 6151, 8221, 10639, 13411, 16529, 19997, 23813, 27983, 32503, 37369, 42589, 48163, 54083, 60353, 66977, 73939],
      [317, 499, 677, 859, 1039, 1361, 2029, 3049, 4423, 6151, 8221, 10639, 13411, 16529, 19997, 23813, 27983, 32503, 37369, 42589, 48163, 54083, 60353, 66977, 73939],
      [317, 499, 677, 859, 1039, 1361, 2029, 3049, 4423, 6151, 8221, 10639, 13411, 16529, 19997, 23813, 27983, 32503, 37369, 42589, 48163, 54083, 60353, 66977, 73939],
      [317, 499, 677, 859, 1039, 1361, 2029, 3049, 4423, 6151, 8221, 10639, 13411, 16529, 19997, 23813, 27983, 32503, 37369, 42589, 48163, 54083, 60353, 66977, 73939]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_23_73939_81281
  · exact cover_23_73939_81283

theorem cover_22_66943_73943 : Covered 354 22 66943 73943 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [81283, 81293])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73943],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73943],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73943],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73943]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_23_73943_81283
  · exact cover_23_73943_81293

theorem cover_22_66943_73951 : Covered 354 22 66943 73951 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [81299, 81307])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73951],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73951],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73951],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73951]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_23_73951_81299
  · exact cover_23_73951_81307

theorem cover_22_66943_73961 : Covered 354 22 66943 73961 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [81307, 81331])
    (prefixes := [
      [283, 467, 821, 1523, 2579, 3989, 5749, 7853, 10303, 13099, 16249, 19753, 23609, 27817, 32371, 37277, 42533, 48121, 54059, 60343, 66977, 73961],
      [283, 467, 821, 1523, 2579, 3989, 5749, 7853, 10303, 13099, 16249, 19753, 23609, 27817, 32371, 37277, 42533, 48121, 54059, 60343, 66977, 73961],
      [283, 467, 821, 1523, 2579, 3989, 5749, 7853, 10303, 13099, 16249, 19753, 23609, 27817, 32371, 37277, 42533, 48121, 54059, 60343, 66977, 73961]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_23_73961_81307
  · exact cover_23_73961_81331

theorem cover_22_66943_73973 : Covered 354 22 66943 73973 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [81331, 81343, 81349, 81353])
    (prefixes := [
      [271, 449, 631, 977, 1669, 2713, 4099, 5839, 7927, 10369, 13163, 16301, 19793, 23629, 27817, 32359, 37253, 42499, 48091, 54037, 60331, 66977, 73973],
      [271, 449, 631, 977, 1669, 2713, 4099, 5839, 7927, 10369, 13163, 16301, 19793, 23629, 27817, 32359, 37253, 42499, 48091, 54037, 60331, 66977, 73973],
      [271, 449, 631, 977, 1669, 2713, 4099, 5839, 7927, 10369, 13163, 16301, 19793, 23629, 27817, 32359, 37253, 42499, 48091, 54037, 60331, 66977, 73973]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact cover_23_73973_81331
  · exact cover_23_73973_81343
  · exact cover_23_73973_81349
  · exact cover_23_73973_81353

theorem cover_22_66947_73939 : Covered 354 22 66947 73939 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [81281, 81283])
    (prefixes := [
      [317, 499, 677, 859, 1039, 1361, 2029, 3049, 4423, 6151, 8221, 10639, 13411, 16529, 19997, 23813, 27983, 32503, 37369, 42589, 48163, 54083, 60353, 66977, 73939],
      [317, 499, 677, 859, 1039, 1361, 2029, 3049, 4423, 6151, 8221, 10639, 13411, 16529, 19997, 23813, 27983, 32503, 37369, 42589, 48163, 54083, 60353, 66977, 73939],
      [317, 499, 677, 859, 1039, 1361, 2029, 3049, 4423, 6151, 8221, 10639, 13411, 16529, 19997, 23813, 27983, 32503, 37369, 42589, 48163, 54083, 60353, 66977, 73939]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_23_73939_81281
  · exact cover_23_73939_81283

theorem cover_22_66947_73943 : Covered 354 22 66947 73943 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [81283, 81293])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73943],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73943]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_23_73943_81283
  · exact cover_23_73943_81293

theorem cover_22_66947_73951 : Covered 354 22 66947 73951 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [81299, 81307])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73951],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73951]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_23_73951_81299
  · exact cover_23_73951_81307

theorem cover_22_66947_73961 : Covered 354 22 66947 73961 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [81307])
    (prefixes := [
      [283, 467, 821, 1523, 2579, 3989, 5749, 7853, 10303, 13099, 16249, 19753, 23609, 27817, 32371, 37277, 42533, 48121, 54059, 60343, 66977, 73961],
      [283, 467, 821, 1523, 2579, 3989, 5749, 7853, 10303, 13099, 16249, 19753, 23609, 27817, 32371, 37277, 42533, 48121, 54059, 60343, 66977, 73961],
      [283, 467, 821, 1523, 2579, 3989, 5749, 7853, 10303, 13099, 16249, 19753, 23609, 27817, 32371, 37277, 42533, 48121, 54059, 60343, 66977, 73961]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_23_73961_81307

theorem cover_22_66947_73973 : Covered 354 22 66947 73973 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [81331, 81343, 81349, 81353])
    (prefixes := [
      [271, 449, 631, 977, 1669, 2713, 4099, 5839, 7927, 10369, 13163, 16301, 19793, 23629, 27817, 32359, 37253, 42499, 48091, 54037, 60331, 66977, 73973],
      [271, 449, 631, 977, 1669, 2713, 4099, 5839, 7927, 10369, 13163, 16301, 19793, 23629, 27817, 32359, 37253, 42499, 48091, 54037, 60331, 66977, 73973]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact cover_23_73973_81331
  · exact cover_23_73973_81343
  · exact cover_23_73973_81349
  · exact cover_23_73973_81353

theorem cover_22_66949_73939 : Covered 354 22 66949 73939 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [81281, 81283])
    (prefixes := [
      [317, 499, 677, 859, 1039, 1361, 2029, 3049, 4423, 6151, 8221, 10639, 13411, 16529, 19997, 23813, 27983, 32503, 37369, 42589, 48163, 54083, 60353, 66977, 73939],
      [317, 499, 677, 859, 1039, 1361, 2029, 3049, 4423, 6151, 8221, 10639, 13411, 16529, 19997, 23813, 27983, 32503, 37369, 42589, 48163, 54083, 60353, 66977, 73939],
      [317, 499, 677, 859, 1039, 1361, 2029, 3049, 4423, 6151, 8221, 10639, 13411, 16529, 19997, 23813, 27983, 32503, 37369, 42589, 48163, 54083, 60353, 66977, 73939]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_23_73939_81281
  · exact cover_23_73939_81283

theorem cover_22_66949_73943 : Covered 354 22 66949 73943 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [81283])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73943],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73943]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  subst z
  exact cover_23_73943_81283

theorem cover_22_66949_73951 : Covered 354 22 66949 73951 := by
  refine cover_of_interval_row checkedPrime_sound
    (by decide) seed177 seed177_walk (by decide) (pending := [81299, 81307])
    (prefixes := [
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73951],
      [251, 599, 1301, 2357, 3767, 5531, 7649, 10111, 12923, 16087, 19603, 23473, 27697, 32257, 37171, 42437, 48049, 54013, 60317, 66959, 73951]
    ]) (by decide +kernel) ?_
  intro z member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact cover_23_73951_81299
  · exact cover_23_73951_81307

end PrimeChainCover
