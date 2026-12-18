-- Prefix coverage argument from ElonSG's comment 7825882335, CC BY 4.0.
-- Modified to use exact trial division for both path certificates and successor lists.
import Target
import Mathlib.Data.List.GetD
import Mathlib.Tactic

namespace PrimeChainCover

def Step (B x y z : ℕ) : Prop :=
  y < z ∧ z.Prime ∧ z+x ≤ 2*y+B ∧ 2*y ≤ z+x+B

def Walk (B : ℕ) : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | x, y, z :: zs => Step B x y z ∧ Walk B y z zs

private theorem walk_iff_indexed {B x y : ℕ} {zs : List ℕ} :
    Walk B x y zs ↔
      ∀ i, i+2 < (x::y::zs).length →
        Step B ((x::y::zs).getD i 0) ((x::y::zs).getD (i+1) 0)
          ((x::y::zs).getD (i+2) 0) := by
  induction zs generalizing x y with
  | nil => simp [Walk]
  | cons z zs ih =>
    constructor
    · intro valid i hi
      rcases valid with ⟨step,rest⟩
      cases i with
      | zero => exact step
      | succ i => exact ih.mp rest i (by simpa using hi)
    · intro indexed
      refine ⟨indexed 0 (by simp), ih.mpr ?_⟩
      intro i hi
      exact indexed (i+1) (by simpa using hi)

theorem chain_iff_walk {B : ℕ} {zs : List ℕ} :
    chain181437 B (2::3::zs) ↔ Walk B 2 3 zs := by
  rw [walk_iff_indexed]
  constructor
  · intro chain i hi
    have hp : ((2::3::zs).getD (i+2) 0).Prime := by
      apply chain.2.1
      rw [List.getD_eq_getElem _ _ hi]
      exact List.getElem_mem ..
    exact ⟨chain.2.2.1 (i+1) hi, hp, chain.2.2.2 i hi⟩
  · intro indexed
    refine ⟨⟨zs, rfl⟩, ?_, ?_, fun i hi => (indexed i hi).2.2⟩
    · intro p mem
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem mem
      rw [← List.getD_eq_getElem _ 0 hi]
      cases i with
      | zero => exact Nat.prime_two
      | succ i =>
        cases i with
        | zero => exact Nat.prime_three
        | succ i => exact (indexed i hi).2.1
    · intro i hi
      cases i with
      | zero => change 2 < 3; decide
      | succ i => exact (indexed i hi).1

private theorem tighten {B x y : ℕ} {zs : List ℕ} (even : B % 2 = 0)
    (oddX : x % 2 = 1) (oddY : y % 2 = 1) (largeY : 3 ≤ y)
    (high : Walk (B+1) x y zs) : Walk B x y zs := by
  induction zs generalizing x y with
  | nil => trivial
  | cons z zs ih =>
    rcases high with ⟨⟨inc, prime, up, down⟩, rest⟩
    have oddZ := prime.eq_two_or_odd.resolve_left (by omega)
    exact ⟨⟨inc, prime, by omega, by omega⟩, ih oddY oddZ (by omega) rest⟩

private theorem walk_take {B x y : ℕ} {zs : List ℕ} (h : Walk B x y zs)
    (k : ℕ) : Walk B x y (zs.take k) := by
  induction zs generalizing x y k with
  | nil => simpa using h
  | cons z zs ih =>
    cases k with
    | zero => trivial
    | succ k => exact ⟨h.1, ih h.2 k⟩

def endpoint (x y : ℕ) (zs : List ℕ) : ℕ × ℕ :=
  zs.foldl (fun pair z => (pair.2,z)) (x,y)

private theorem walk_append {B x y : ℕ} {left right : List ℕ}
    (h : Walk B x y left)
    (next : Walk B (endpoint x y left).1 (endpoint x y left).2 right) :
    Walk B x y (left ++ right) := by
  induction left generalizing x y with
  | nil => exact next
  | cons z zs ih => exact ⟨h.1, ih h.2 next⟩

def Covered (B depth x y : ℕ) : Prop :=
  ∀ zs, Walk B x y zs → ∃ result, Walk B 2 3 result ∧ result.length + 2 = depth + zs.length

theorem cover_here {B depth x y : ℕ} (depthMin : 2 ≤ depth) (replacement : List ℕ)
    (walk : Walk B 2 3 replacement) (endAt : endpoint 2 3 replacement = (x,y))
    (len : depth ≤ replacement.length + 2) : Covered B depth x y := by
  intro zs tailWalk
  have appended : Walk B 2 3 (replacement ++ zs) := walk_append walk (by simpa [endAt] using tailWalk)
  let k := depth + zs.length - 2
  have bound : k ≤ (replacement ++ zs).length := by simp [k]; omega
  refine ⟨_, walk_take appended k, ?_⟩
  rw [List.length_take, min_eq_left bound]
  change depth + zs.length - 2 + 2 = depth + zs.length
  omega

theorem cover_next {B depth x y : ℕ} (depthMin : 2 ≤ depth) (seed : List ℕ)
    (walk : Walk B 2 3 seed) (len : depth ≤ seed.length + 2)
    (next : ∀ z, Step B x y z → Covered B (depth+1) y z) :
    Covered B depth x y := by
  intro zs high
  cases zs with
  | nil =>
    let k := depth-2
    have bound : k ≤ seed.length := by unfold k; omega
    refine ⟨_, walk_take walk k, ?_⟩
    rw [List.length_take, min_eq_left bound]
    simp [k]
    omega
  | cons z zs =>
    obtain ⟨w, wl, eq⟩ := next z high.1 zs high.2
    exact ⟨w, wl, by simp only [List.length_cons]; omega⟩

def sieve (z : ℕ) : Bool :=
  decide (2 ≤ z) && (List.range' 2 (z.sqrt - 1)).all (fun d => decide (z % d ≠ 0))

theorem sieve_iff_prime (z : ℕ) : sieve z = true ↔ z.Prime := by
  rw [Nat.prime_def_le_sqrt, sieve, Bool.and_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨large, divides⟩
    refine ⟨large, fun d lo hi h => ?_⟩
    have mem : d ∈ List.range' 2 (z.sqrt - 1) := by
      rw [List.mem_range'_1]
      omega
    have remains := of_decide_eq_true (List.all_eq_true.mp divides d mem)
    exact remains (Nat.mod_eq_zero_of_dvd h)
  · rintro ⟨large, prime⟩
    refine ⟨large, List.all_eq_true.mpr ?_⟩
    intro d mem
    rw [List.mem_range'_1] at mem
    exact decide_eq_true (fun h => prime d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero h))

def successors (B x y : ℕ) : List ℕ :=
  let lo := max (y+1) (2*y-(x+B))
  let hi := 2*y+B-x
  (List.range' lo (hi+1-lo)).filter sieve

theorem mem_successors {B x y z : ℕ} (step : Step B x y z) :
    z ∈ successors B x y := by
  rcases step with ⟨inc,prime,upper,lower⟩
  simp only [successors, List.mem_filter, List.mem_range'_1]
  exact ⟨⟨by omega, by omega⟩, (sieve_iff_prime z).mpr prime⟩

def checkWalk (certPrime : ℕ → Bool) (B : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | x, y, z :: zs => (certPrime z && decide (y < z ∧ z+x ≤ 2*y+B ∧ 2*y ≤ z+x+B)) &&
      checkWalk certPrime B y z zs

theorem walk_of_check {certPrime : ℕ → Bool} (prime : ∀ z, certPrime z = true → z.Prime)
    {B x y : ℕ} {zs : List ℕ} (good : checkWalk certPrime B x y zs = true) : Walk B x y zs := by
  induction zs generalizing x y with
  | nil => trivial
  | cons z zs ih =>
    obtain ⟨bounds, rest⟩ := Bool.and_eq_true_iff.mp good
    obtain ⟨p, inequalities⟩ := Bool.and_eq_true_iff.mp bounds
    obtain ⟨inc, upper, lower⟩ := of_decide_eq_true inequalities
    exact ⟨⟨inc, prime z p, upper, lower⟩, ih rest⟩

/-- For each successor, use either a checked path or a deeper checked node. -/
def ForkRow := List (ℕ × Option (List ℕ))

def checkFork (certPrime : ℕ → Bool) (B depth x y : ℕ)
    (pending : List ℕ) (row : ForkRow) : Bool :=
  (row.map Prod.fst == successors B x y) && row.all fun (z, path) =>
    match path with
    | none => pending.contains z
    | some w =>
      checkWalk certPrime B 2 3 w && decide (endpoint 2 3 w = (y,z) ∧ depth+1 ≤ w.length+2)

theorem cover_of_checked_fork {certPrime : ℕ → Bool}
    (prime : ∀ z, certPrime z = true → z.Prime)
    {B depth x y : ℕ} {pending : List ℕ} {row : ForkRow}
    (depthMin : 2 ≤ depth) (seed : List ℕ) (walk : Walk B 2 3 seed)
    (length : depth ≤ seed.length + 2)
    (checked : checkFork certPrime B depth x y pending row = true)
    (deeper : ∀ z ∈ pending, Covered B (depth+1) y z) :
    Covered B depth x y := by
  obtain ⟨same, valid⟩ := Bool.and_eq_true_iff.mp checked
  have same := beq_iff_eq.mp same
  apply cover_next depthMin seed walk length
  intro z step
  have listed : z ∈ row.map Prod.fst := same ▸ mem_successors step
  obtain ⟨⟨c,path⟩, mem, rfl⟩ := List.mem_map.mp listed
  have verified := List.all_eq_true.mp valid _ mem
  cases path with
  | none => exact deeper c (List.contains_iff_mem.mp verified)
  | some w =>
    obtain ⟨valid, rest⟩ := Bool.and_eq_true_iff.mp verified
    obtain ⟨lastPair, len⟩ := of_decide_eq_true rest
    exact cover_here (by omega) w (walk_of_check prime valid) lastPair len

theorem cover_from_exceptional {B : ℕ} (even : B % 2 = 0)
    (covered : Covered B 3 3 (B+5)) (t : ℕ) :
    length181437 (B+1) t ↔ length181437 B t := by
  constructor
  · rintro ⟨xs, chain, len⟩
    obtain ⟨zs, rfl⟩ := chain.1
    have high := chain_iff_walk.mp chain
    cases zs with
    | nil => exact ⟨_, (chain_iff_walk (zs := [])).mpr trivial, len⟩
    | cons p zs =>
      rcases high with ⟨⟨inc, prime, up, down⟩, rest⟩
      have odd := prime.eq_two_or_odd.resolve_left (by omega)
      have small : Walk B 3 p zs := tighten even (by decide) odd (by omega) rest
      by_cases exceptional : p = B+5
      · subst p
        obtain ⟨w, wl, sized⟩ := covered zs small
        exact ⟨2::3::w, chain_iff_walk.mpr wl, by simp at len ⊢; omega⟩
      · exact ⟨_, chain_iff_walk.mpr
          (show Walk B 2 3 (p::zs) from ⟨⟨inc,prime,by omega,by omega⟩,small⟩),len⟩
  · rintro ⟨xs, chain, len⟩
    refine ⟨xs, ⟨chain.1, chain.2.1, chain.2.2.1, ?_⟩, len⟩
    intro i hi
    obtain ⟨up,down⟩ := chain.2.2.2 i hi
    exact ⟨by omega, by omega⟩

end PrimeChainCover

#print axioms PrimeChainCover.cover_from_exceptional
