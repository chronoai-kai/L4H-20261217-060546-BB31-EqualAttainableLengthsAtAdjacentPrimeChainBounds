import IntervalCover

namespace PrimeChainCover

def seed177 : List ℕ := [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149]
theorem seed177_walk : Walk 354 2 3 seed177 :=
  walk_of_check checkedPrime_sound (by decide +kernel)

end PrimeChainCover
