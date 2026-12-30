-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 snowmanonice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.List.Sublists
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith

-- Deterministic lemmas for the high-density construction.
namespace GridAudit

variable {I : Type} [LinearOrder I]
variable {S : Set I} {a q : ℕ} {r c v r' c' v' : I → ℕ}
def Pattern (S : Set I) (v v' : I → ℕ) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → y ∈ S → (v x < v y ↔ v' x < v' y)

omit [LinearOrder I] in
theorem pattern_symm (h : Pattern S v v') : Pattern S v' v :=
  fun _ _ hx hy => (h hx hy).symm

/-- A grid selected at both edges of every row and column.
The same-column condition allows only a unit downward step.
It therefore covers both ordinary and pair-swapped columns. -/
structure Grid (S : Set I) (a q : ℕ) (r c v : I → ℕ) : Prop where
  height : 9 ≤ a
  width : 9 ≤ q
  rows : ∀ ⦃x⦄, x ∈ S → r x < a
  cols : ∀ ⦃x⦄, x ∈ S → c x < q
  pos : ∀ ⦃x y⦄, x ∈ S → y ∈ S →
    (x < y ↔ r x < r y ∨ r x = r y ∧ c x < c y)
  val : ∀ ⦃x y⦄, x ∈ S → y ∈ S → c x < c y → v x < v y
  weak : ∀ ⦃x y⦄, x ∈ S → y ∈ S → c x = c y → v x < v y → r x ≤ r y + 1
  nw : ∀ ⦃x⦄, x ∈ S → r x = 0 → c x ≠ 0
  se : ∀ ⦃x⦄, x ∈ S → r x = a-1 → c x ≠ q-1
  right : ∀ i, i < a → ∃ x ∈ S, r x = i ∧ q - q/3 ≤ c x
  left : ∀ i, i < a → ∃ x ∈ S, r x = i ∧ c x < q/3
  top : ∀ j, j < q → ∃ x ∈ S, c x = j ∧ r x < a/3
  bottom : ∀ j, j < q → ∃ x ∈ S, c x = j ∧ a - a/3 ≤ r x

theorem ordinary_weak {i j : ℕ} (lt : i < j) : i ≤ j+1 := by omega

theorem swapped_weak {i j : ℕ}
    (lt : i/2 < j/2 ∨ (i/2 = j/2 ∧ j%2 < i%2)) : i ≤ j+1 := by omega

theorem rows_le (A : Grid S a q r c v) (B : Grid S a q r' c' v')
    (p : Pattern S v v') {i : I} (hi : i ∈ S) : r i ≤ r' i := by
  suffices ∀ t, ∀ x ∈ S, t ≤ r x → t ≤ r' x from this (r i) i hi le_rfl
  intro t
  induction t with
  | zero => exact fun _ _ _ => Nat.zero_le _
  | succ t ih =>
    intro z hz htz
    have ta := A.rows hz
    obtain ⟨x,hx,ex,cx⟩ := A.right t (by omega)
    obtain ⟨y,hy,ey,cy⟩ := A.left (r z) ta
    have step (j) (hj : j ∈ S) (rj : r j = r z) (cj : c j < c x) : t < r' j := by
      have h : x < j := (A.pos hx hj).mpr (Or.inl (by omega))
      have h' := (p hj hx).mp (A.val hj hx cj)
      rcases (B.pos hx hj).mp h with lt|⟨_,lt⟩
      · exact lt_of_le_of_lt (ih _ hx ex.ge) lt
      · exact (h'.not_ge (B.val hx hj lt).le).elim
    by_cases zlow : c z < c x
    · exact step z hz rfl zlow
    · have w := A.width
      have yz : y < z := (A.pos hy hz).mpr (Or.inr ⟨ey,by omega⟩)
      exact lt_of_lt_of_le (step y hy ey (by omega))
        (by rcases (B.pos hy hz).mp yz with h|⟨h,_⟩ <;> omega)

theorem same_rows (A : Grid S a q r c v) (B : Grid S a q r' c' v')
    (p : Pattern S v v') {i : I} (hi : i ∈ S) : r i = r' i :=
  le_antisymm (rows_le A B p hi) (rows_le B A (pattern_symm p) hi)

theorem cols_le (A : Grid S a q r c v) (B : Grid S a q r' c' v')
    (p : Pattern S v v') {i : I} (hi : i ∈ S) : c i ≤ c' i := by
  suffices ∀ t, ∀ x ∈ S, t ≤ c x → t ≤ c' x from this (c i) i hi le_rfl
  intro t
  induction t with
  | zero => exact fun _ _ _ => Nat.zero_le _
  | succ t ih =>
    intro z hz htz
    have tq := A.cols hz
    obtain ⟨x,hx,ex,rx⟩ := A.bottom t (by omega)
    obtain ⟨y,hy,ey,ry⟩ := A.top (c z) tq
    have step (j) (hj : j ∈ S) (cj : c j = c z) (rj : r j ≤ a/3) : t < c' j := by
      have lt := (p hx hj).mp (A.val hx hj (by omega))
      have tx := ih _ hx ex.ge
      rcases lt_trichotomy (c' x) (c' j) with h|h|h
      · omega
      · have u := B.weak hx hj h lt
        rw [← same_rows A B p hx,← same_rows A B p hj] at u
        have := A.height
        omega
      · exact (lt.not_ge (B.val hj hx h).le).elim
    by_cases lt : v z < v y
    · exact step z hz rfl (by have := A.weak hz hy ey.symm lt; omega)
    · have u := step y hy ey ry.le
      apply lt_of_lt_of_le u
      by_contra! h
      exact lt ((p hz hy).mpr (B.val hz hy h))

theorem recover_cell (A : Grid S a q r c v) (B : Grid S a q r' c' v')
    (p : Pattern S v v') {i : I} (hi : i ∈ S) : r i = r' i ∧ c i = c' i :=
  ⟨same_rows A B p hi,le_antisymm (cols_le A B p hi) (cols_le B A (pattern_symm p) hi)⟩

/-- A selected grid is indecomposable for direct sums. Every nontrivial
position cut has an inversion across it. Only the two missing corners
and reachability of the four sides matter. -/
theorem no_split (A : Grid S a q r c v) (L : I → Prop)
    (first : ∃ x ∈ S, L x) (last : ∃ x ∈ S, ¬ L x)
    (seq : ∀ x ∈ S, ∀ y ∈ S, L x → ¬ L y → x < y)
    (ord : ∀ x ∈ S, ∀ y ∈ S, L x → ¬ L y → v x < v y) : False := by
  have ha := A.height
  have hq := A.width
  obtain ⟨x,hx,fx⟩ : ∃ x ∈ S, L x ∧ r x = 0 := by
    obtain ⟨i,hi,h⟩ := first
    by_cases w : r i = 0
    · exact ⟨i,hi,h,w⟩
    obtain ⟨x,hx,ex,_⟩ := A.left 0 (by omega)
    refine ⟨x,hx,?_,ex⟩
    by_contra v
    exact (seq i hi x hx h v).not_ge ((A.pos hx hi).mpr (Or.inl (by omega))).le
  obtain ⟨y,hy,fy⟩ : ∃ y ∈ S, ¬ L y ∧ r y = a-1 := by
    obtain ⟨i,hi,h⟩ := last
    by_cases w : r i = a-1
    · exact ⟨i,hi,h,w⟩
    obtain ⟨y,hy,ey,_⟩ := A.right (a-1) (by omega)
    refine ⟨y,hy,?_,ey⟩
    have := A.rows hi
    intro v
    exact (seq y hy i hi v h).not_ge ((A.pos hi hy).mpr (Or.inl (by omega))).le
  obtain ⟨s,hs,cs,rs⟩ := A.bottom 0 (by omega)
  obtain ⟨t,ht,ct,rt⟩ := A.top (q-1) (by omega)
  have sl : L s := by
    by_contra h
    have := A.nw hx fx.2
    exact (ord x hx s hs fx.1 h).not_ge (A.val hs hx (by omega)).le
  have tl : ¬ L t := by
    intro h
    have u := A.se hy fy.2
    have := A.cols hy
    exact (ord t ht y hy h fy.1).not_ge (A.val hy ht (by omega)).le
  exact (seq s hs t ht sl tl).not_ge ((A.pos ht hs).mpr (Or.inl (by omega))).le

open Finset
open scoped Classical

variable [Fintype I]

theorem capacity (A : Grid S a q r c v) :
    (univ.filter fun x => x ∈ S).card ≤ a*q := by
  suffices (univ.filter fun x => x ∈ S).card ≤ (range a ×ˢ range q).card by
    simpa using this
  refine card_le_card_of_injOn (fun x => (r x,c x)) ?_ ?_
  · intro x hx
    have s := (mem_filter.mp hx).2
    exact mem_product.mpr ⟨mem_range.mpr (A.rows s),mem_range.mpr (A.cols s)⟩
  · intro x hx y hy h
    have s := (mem_filter.mp hx).2
    have t := (mem_filter.mp hy).2
    change (r x,c x) = (r y,c y) at h
    rcases lt_trichotomy x y with lt|eq|lt
    · have z := (A.pos s t).mp lt
      simp only [Prod.mk.injEq] at h
      omega
    · exact eq
    · have z := (A.pos t s).mp lt
      simp only [Prod.mk.injEq] at h
      omega

def Special (j k b : ℕ) : Prop := b = j ∨ b+1 = k

/-- The selected word after stripping the two potential largest letters.
Block j is V and block k-1 is C. One or more nonempty Q blocks separate
them. The barrier may be any set of more than 2D selected letters in T. -/
structure Layout (S : Set I) (j k q D : ℕ) (height : ℕ → ℕ)
    (b r c v : I → ℕ) : Prop where
  gap : j+2 < k
  bound : ∀ ⦃x⦄, x ∈ S → b x < k
  pos : ∀ ⦃x y⦄, x ∈ S → y ∈ S → b x < b y → x < y
  clean : ∀ ⦃x y⦄, x ∈ S → y ∈ S → b x < b y → ¬ Special j k (b y) → v x < v y
  cap : ∀ t, t < k → height t * q ≤ 2*D
  grid : ∀ t, t < k → Grid {x | x ∈ S ∧ b x = t} (height t) q r c v
  barrier : ∃ U : Finset I, 2*D < U.card ∧
    ∀ x ∈ U, x ∈ S ∧ b x < j ∧
      ∀ y ∈ S, Special j k (b y) → v y < v x

variable {j k D : ℕ} {height : ℕ → ℕ} {b b' : I → ℕ}

theorem preceding (A : Layout S j k q D height b r c v) {x : I} (hx : x ∈ S) :
    Special j k (b x) ↔ 2*D < (univ.filter fun z => z ∈ S ∧ z < x ∧ v x < v z).card := by
  constructor
  · intro spec
    obtain ⟨U,hu,g⟩ := A.barrier
    apply lt_of_lt_of_le hu
    apply card_le_card
    intro y hy
    obtain ⟨s,t,f⟩ := g y hy
    have := A.gap
    unfold Special at spec
    exact mem_filter.mpr ⟨mem_univ _,s,A.pos s hx (by omega),f x hx spec⟩
  · intro large
    by_contra h
    have w := (capacity (A.grid _ (A.bound hx))).trans (A.cap _ (A.bound hx))
    apply large.not_ge
    refine le_trans (card_le_card ?_) w
    intro y hy
    obtain ⟨s,t,f⟩ := (mem_filter.mp hy).2
    have member {T : Set I} (h : y ∈ T) : y ∈ univ.filter fun x => x ∈ T :=
      mem_filter.mpr ⟨mem_univ _,h⟩
    refine member ⟨s,?_⟩
    rcases lt_trichotomy (b y) (b x) with lt|eq|lt
    · exact (f.not_ge (A.clean s hx lt h).le).elim
    · exact eq
    · exact (t.not_ge (A.pos hx s lt).le).elim

theorem special_same (A : Layout S j k q D height b r c v)
    (B : Layout S j k q D height b' r' c' v') (p : Pattern S v v')
    {x : I} (hx : x ∈ S) : Special j k (b x) ↔ Special j k (b' x) := by
  have eq : (univ.filter fun z => z ∈ S ∧ z < x ∧ v x < v z) =
      (univ.filter fun z => z ∈ S ∧ z < x ∧ v' x < v' z) := by
    ext z
    by_cases h : z ∈ S
    · simp [h,p hx h]
    · simp [h]
  rw [preceding A hx,preceding B hx,eq]

omit [Fintype I] in
theorem inhabited_grid (A : Grid S a q r c v) : S.Nonempty := by
  have := A.height
  obtain ⟨x,hx,_⟩ := A.left 0 (by omega)
  exact ⟨x,hx⟩

theorem first_special (A : Layout S j k q D height b r c v)
    (B : Layout S j k q D height b' r' c' v') (p : Pattern S v v')
    {x : I} (hx : x ∈ S) (e : b x = j) : b' x = j := by
  have gap := A.gap
  obtain ⟨y,hy,ey⟩ := inhabited_grid (A.grid (j+1) (by omega))
  have spec := (special_same A B p hx).mp (Or.inl e)
  have reg : ¬ Special j k (b' y) := by
    rw [← special_same A B p hy]
    unfold Special
    omega
  have lt := A.pos hx hy (by omega)
  have base := B.bound hy
  by_contra h
  apply lt.not_ge
  apply le_of_lt
  apply B.pos hy hx
  unfold Special at spec reg
  omega

theorem no_block_growth (A : Layout S j k q D height b r c v)
    (B : Layout S j k q D height b' r' c' v') (p : Pattern S v v')
    {x y : I} (hx : x ∈ S) (hy : y ∈ S) (e : b x = b y) : ¬ b' x < b' y := by
  intro lt
  have sp : ¬ Special j k (b x) := by
    intro s
    have u := (special_same A B p hx).mp s
    have w := (special_same A B p hy).mp (e ▸ s)
    have h : b x = j := first_special B A (pattern_symm p) hx (by
      have := B.bound hy
      unfold Special at u
      omega)
    have eq := first_special A B p hy (e.symm.trans h)
    unfold Special at u w
    have := A.gap
    omega
  let W := {z | z ∈ S ∧ b z = b x}
  have reg {z} (hz : z ∈ W) : ¬ Special j k (b' z) := by
    rw [← special_same A B p hz.1,hz.2]
    exact sp
  apply no_split (A.grid _ (A.bound hx)) (fun z => b' z ≤ b' x)
    ⟨x,⟨hx,rfl⟩,le_rfl⟩ ⟨y,⟨hy,e.symm⟩,lt.not_ge⟩
  · intro a ha d hd f g
    exact B.pos ha.1 hd.1 (by omega)
  · intro a ha d hd f g
    exact (p ha.1 hd.1).mpr (B.clean ha.1 hd.1 (by omega) (reg hd))

theorem same_block (A : Layout S j k q D height b r c v)
    (B : Layout S j k q D height b' r' c' v') (p : Pattern S v v')
    {x y : I} (hx : x ∈ S) (hy : y ∈ S) (e : b x = b y) : b' x = b' y :=
  le_antisymm (le_of_not_gt (no_block_growth A B p hy hx e.symm))
    (le_of_not_gt (no_block_growth A B p hx hy e))

theorem label_le (A : Layout S j k q D height b r c v)
    (B : Layout S j k q D height b' r' c' v') (p : Pattern S v v')
    {i : I} (hi : i ∈ S) : b i ≤ b' i := by
  suffices ∀ t, ∀ z ∈ S, t ≤ b z → t ≤ b' z from this _ _ hi le_rfl
  intro t
  induction t with
  | zero => exact fun _ _ _ => Nat.zero_le _
  | succ t ih =>
    intro z hz lt
    have := A.bound hz
    obtain ⟨x,hx,ex⟩ := inhabited_grid (A.grid t (by omega))
    have u := ih x hx ex.ge
    have a : b x < b z := by omega
    have h := A.pos hx hz a
    rcases lt_trichotomy (b' x) (b' z) with w|w|w
    · omega
    · exact (a.ne (same_block B A (pattern_symm p) hx hz w)).elim
    · exact (h.not_ge (B.pos hz hx w).le).elim

theorem label_eq (A : Layout S j k q D height b r c v)
    (B : Layout S j k q D height b' r' c' v') (p : Pattern S v v')
    {i : I} (hi : i ∈ S) : b i = b' i :=
  le_antisymm (label_le A B p hi) (label_le B A (pattern_symm p) hi)

/-- Equal restricted patterns recover every block and cell, including those
in both interleaved pairs. The same argument works for all padding sizes
once the capacity, barrier and edge inequalities in Layout have been met. -/
theorem global_recovery (A : Layout S j k q D height b r c v)
    (B : Layout S j k q D height b' r' c' v') (p : Pattern S v v')
    {i : I} (hi : i ∈ S) : b i = b' i ∧ r i = r' i ∧ c i = c' i := by
  refine ⟨label_eq A B p hi,?_⟩
  have h : {x | x ∈ S ∧ b' x = b i} = {x | x ∈ S ∧ b x = b i} := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx,label_eq A B p hx]
    · simp [hx]
  have y := B.grid _ (A.bound hi)
  rw [h] at y
  exact recover_cell (A.grid _ (A.bound hi)) y (fun _ _ hx hz => p hx.1 hz.1) ⟨hi,rfl⟩

def body (H N : Set I) : Set I := {x | x ∉ H ∧ x ∉ N}

/-- The selected word before stripping letters. H is the chosen high
initial letter if present, N the chosen peak if present. A nonempty Q
barrier certifies how many selected letters must follow a selected peak. -/
structure Decorated (H N : Set I) (j k q D : ℕ) (height : ℕ → ℕ)
    (b r c v : I → ℕ) : Prop where
  layout : Layout (body H N) j k q D height b r c v
  before : 2 ≤ j
  disjoint : ∀ ⦃x⦄, x ∈ H → x ∉ N
  first : ∀ ⦃x⦄, x ∈ H → ∀ y, x ≠ y → x < y
  high : ∀ ⦃x y⦄, x ∈ H → y ∈ body H N → v y < v x
  peak : ∀ ⦃x⦄, x ∈ N → ∀ y, x ≠ y → v y < v x
  slot : ∀ ⦃x y⦄, x ∈ N → y ∈ body H N → (x < y ↔ j ≤ b y)
  tailCap : height (k-2)*q + height (k-1)*q ≤ 2*D
  manyQ : ∃ U : Finset I, 2*D < U.card ∧
    ∀ x ∈ U, x ∈ body H N ∧ j < b x ∧ b x + 1 < k

variable {H N H' N' : Set I}

omit [Fintype I] in
theorem head_rule (A : Decorated H N j k q D height b r c v) (i : I) :
    i ∈ H ↔ (∀ z, i ≠ z → i < z) ∧
      (∀ x y, v i < v x → v i < v y → x = y) := by
  have gap := A.layout.gap
  have j0 := A.before
  constructor
  · intro hi
    refine ⟨A.first hi,?_⟩
    have big (x) (hx : v i < v x) : x ∈ N := by
      have ne : x ≠ i := by rintro rfl; exact lt_irrefl _ hx
      have u : x ∉ H := fun h => (A.first h i ne).not_ge (A.first hi x ne.symm).le
      by_contra h
      exact hx.not_ge (A.high hi (show x ∈ body H N from ⟨u,h⟩)).le
    intro x y hx hy
    by_contra ne
    exact (A.peak (big x hx) y ne).not_ge (A.peak (big y hy) x (Ne.symm ne)).le
  · rintro ⟨first,big⟩
    by_contra hn
    obtain ⟨a,ha,ea⟩ := inhabited_grid (A.layout.grid 0 (by omega))
    have n : i ∉ N := by
      intro h
      have ne : i ≠ a := fun e => ha.2 (e ▸ h)
      have := (A.slot h ha).mp (first a ne)
      omega
    have hi : i ∈ body H N := ⟨hn,n⟩
    have ei : b i = 0 := by
      by_contra h
      have lt := A.layout.pos ha hi (by omega)
      exact lt.not_ge (first a lt.ne').le
    obtain ⟨x,hx,ex⟩ := inhabited_grid (A.layout.grid 1 (by omega))
    obtain ⟨y,hy,ey⟩ := inhabited_grid (A.layout.grid (j+1) (by omega))
    have u := A.layout.clean hi hx (by omega) (by unfold Special; omega)
    have w := A.layout.clean hi hy (by omega) (by unfold Special; omega)
    have := congrArg b (big _ _ u w)
    omega

theorem peak_rule (A : Decorated H N j k q D height b r c v) (i : I) :
    i ∈ N ↔ i ∉ H ∧ (∀ z, i ≠ z → v z < v i) ∧
      2*D < (univ.filter fun z => i < z).card := by
  constructor
  · intro hi
    obtain ⟨U,hU,g⟩ := A.manyQ
    refine ⟨fun h => A.disjoint h hi,A.peak hi,lt_of_lt_of_le hU (card_le_card ?_)⟩
    intro x hx
    obtain ⟨s,lt,_⟩ := g x hx
    exact mem_filter.mpr ⟨mem_univ _,(A.slot hi s).mpr lt.le⟩
  · rintro ⟨h,peak,many⟩
    by_contra no
    have g := A.layout.gap
    have hi : i ∈ body H N := ⟨h,no⟩
    have last : k-2 ≤ b i := by
      by_contra! lt
      obtain ⟨x,hx,ex⟩ := inhabited_grid (A.layout.grid (k-2) (by omega))
      have u := A.layout.clean hi hx (by omega) (by unfold Special; omega)
      exact u.not_ge (peak x (by intro e; rw [e] at lt; omega)).le
    let R (t) : Set I := {x | x ∈ body H N ∧ b x = t}
    let U (t) := (fun W : Set I => univ.filter fun x => x ∈ W) (R t)
    have mark (x) (t) (hx : x ∈ body H N) (e : b x = t) :
        x ∈ U t := by
      have member {T : Set I} (h : x ∈ T) : x ∈ univ.filter fun y => y ∈ T :=
        mem_filter.mpr ⟨mem_univ _,h⟩
      exact member (T := R t) ⟨hx,e⟩
    have sub : (univ.filter fun z => i < z) ⊆ U (k-2) ∪ U (k-1) := by
      intro x hx
      have lt := (mem_filter.mp hx).2
      have h1 : x ∉ H := fun u => lt.not_ge (A.first u i lt.ne').le
      have h2 : x ∉ N := fun u => (peak x lt.ne).not_ge (A.peak u i lt.ne').le
      have u : x ∈ body H N := ⟨h1,h2⟩
      have t : b i ≤ b x := le_of_not_gt fun w => lt.not_ge (A.layout.pos u hi w).le
      have := A.layout.bound u
      rcases (show b x = k-2 ∨ b x = k-1 by omega) with e|e
      · exact mem_union_left _ (mark _ _ u e)
      · exact mem_union_right _ (mark _ _ u e)
    have cap (t) (ht : t < k) : (U t).card ≤ height t*q :=
      capacity (A.layout.grid _ ht)
    apply many.not_ge
    exact (card_le_card sub).trans ((card_union_le _ _).trans ((Nat.add_le_add
      (cap (k-2) (by omega)) (cap (k-1) (by omega))).trans A.tailCap))

omit [Fintype I] in
theorem heads_equal (A : Decorated H N j k q D height b r c v)
    (B : Decorated H' N' j k q D height b' r' c' v')
    (p : Pattern Set.univ v v') : H = H' := by
  have eq (x y) : v x < v y ↔ v' x < v' y :=
    p (Set.mem_univ x) (Set.mem_univ y)
  ext i
  rw [head_rule A,head_rule B]
  simp only [eq]

theorem peaks_equal (A : Decorated H N j k q D height b r c v)
    (B : Decorated H' N' j k q D height b' r' c' v')
    (p : Pattern Set.univ v v') : N = N' := by
  have eq (x y) : v x < v y ↔ v' x < v' y :=
    p (Set.mem_univ x) (Set.mem_univ y)
  ext i
  rw [peak_rule A,peak_rule B,heads_equal A B p]
  simp only [eq]

abbrev Cell := Bool ⊕ (ℕ × ℕ × ℕ)

noncomputable def cell (H N : Set I) (b r c : I → ℕ) (i : I) : Cell :=
  if i ∈ H then .inl false else if i ∈ N then .inl true
  else .inr (b i,r i,c i)

theorem decorated_recovery (A : Decorated H N j k q D height b r c v)
    (B : Decorated H' N' j k q D height b' r' c' v')
    (p : Pattern Set.univ v v') : cell H N b r c = cell H' N' b' r' c' := by
  have hh := heads_equal A B p
  have hn := peaks_equal A B p
  subst H' N'
  funext i
  by_cases h : i ∈ H
  · simp [cell,h]
  by_cases u : i ∈ N
  · simp [cell,h,u]
  have sub : Pattern (body H N) v v' :=
    fun _ _ _ _ => p (Set.mem_univ _) (Set.mem_univ _)
  obtain ⟨eb,er,ec⟩ := global_recovery A.layout B.layout sub (show i ∈ body H N from ⟨h,u⟩)
  simp [cell,h,u,eb,er,ec]

/-- Instances use the selected sequence's actual positions and increasing
value comparisons. The mask is the set of occupied blocks and cells. -/
def Realizes (j k q D : ℕ) (height : ℕ → ℕ)
    {m : ℕ} (v : Fin m → ℕ) (U : Finset Cell) : Prop :=
  ∃ (H N : Set (Fin m)) (b r c : Fin m → ℕ),
    Decorated H N j k q D height b r c v ∧
    ∀ z, z ∈ U ↔ ∃ i, cell H N b r c i = z

theorem realizes_unique {m n : ℕ} {v : Fin m → ℕ} {v' : Fin n → ℕ}
    {U U' : Finset Cell} (A : Realizes j k q D height v U)
    (B : Realizes j k q D height v' U')
    (lengths : m = n)
    (h : ∀ i t : ℕ, ∀ hi : i < m, ∀ ht : t < m,
      v ⟨i,hi⟩ < v ⟨t,ht⟩ ↔ v' ⟨i,lengths ▸ hi⟩ < v' ⟨t,lengths ▸ ht⟩) : U = U' := by
  subst n
  have pat : Pattern Set.univ v v' := by
    rintro ⟨i,hi⟩ ⟨t,ht⟩ _ _
    exact h i t hi ht
  obtain ⟨H,N,b,r,c,first,mask⟩ := A
  obtain ⟨H',N',b',r',c',second,mask'⟩ := B
  have e := decorated_recovery first second pat
  ext z
  rw [mask,mask',e]

/-- Same formula as in OMA.S_oeis_a371823.SamePattern, so this lemma
does not require a particular standardization map or output length. -/
def SamePattern (xs ys : List ℕ) : Prop :=
  ∃ h : xs.length = ys.length,
    ∀ i t : ℕ, ∀ hi : i < xs.length, ∀ ht : t < xs.length,
      xs.get ⟨i,hi⟩ < xs.get ⟨t,ht⟩ ↔
        ys.get ⟨i,h ▸ hi⟩ < ys.get ⟨t,h ▸ ht⟩

theorem pattern_count (F : List ℕ → List ℕ)
    (sound : ∀ x y, F x = F y → SamePattern x y)
    (π : List ℕ) (good : Finset (Finset Cell))
    (word : Finset Cell → List ℕ)
    (sub : ∀ U ∈ good, word U ∈ π.sublists)
    (rep : ∀ U ∈ good, Realizes j k q D height (word U).get U) :
    good.card ≤ (π.sublists.toFinset.image F).card := by
  refine card_le_card_of_injOn (fun U => F (word U)) ?_ ?_
  · intro U hU
    exact mem_image.mpr ⟨word U,List.mem_toFinset.mpr (sub U hU),rfl⟩
  · intro U hU V hV eq
    obtain ⟨e,h⟩ := sound (word U) (word V) eq
    exact realizes_unique (rep _ hU) (rep _ hV) e h

end GridAudit

#print axioms GridAudit.pattern_symm
#print axioms GridAudit.ordinary_weak
#print axioms GridAudit.swapped_weak
#print axioms GridAudit.rows_le
#print axioms GridAudit.same_rows
#print axioms GridAudit.cols_le
#print axioms GridAudit.recover_cell
#print axioms GridAudit.no_split
#print axioms GridAudit.capacity
#print axioms GridAudit.preceding
#print axioms GridAudit.special_same
#print axioms GridAudit.inhabited_grid
#print axioms GridAudit.first_special
#print axioms GridAudit.no_block_growth
#print axioms GridAudit.same_block
#print axioms GridAudit.label_le
#print axioms GridAudit.label_eq
#print axioms GridAudit.global_recovery
#print axioms GridAudit.head_rule
#print axioms GridAudit.peak_rule
#print axioms GridAudit.heads_equal
#print axioms GridAudit.peaks_equal
#print axioms GridAudit.decorated_recovery
#print axioms GridAudit.realizes_unique
#print axioms GridAudit.pattern_count
