-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 snowmanonice
import GridRecovery
import Mathlib.Data.Finset.Max
-- Decoding the variable-height history prefix.
open GridAudit Finset
open scoped Classical
namespace HistoryAudit

variable {I : Type} [LinearOrder I]
variable {K E K' E' S H H' : Set I} {r c v r' c' v' : I → ℕ} {m m' : I}

/-- Only the first and last two letters of K are required to be high
anchors. This allows a single selected high point in the first segment. -/
structure Anchors (K E : Set I) (v : I → ℕ) : Prop where
  left : ∃ a ∈ K, (∀ z ∈ K, a ≤ z) ∧ (∀ z ∈ E, v z < v a) ∧
    ∃ c ∈ K, ∃ d ∈ K, c < d ∧ v a < v c ∧ v a < v d ∧
    (∀ z ∈ K, z ≤ d) ∧ (∀ z ∈ K, z ≠ d → z ≤ c)

theorem anchors_survive (A : Anchors K E v) (x : I)
    (greatest : ∀ z, z ≠ x → v z < v x) :
    ∃ i ∈ K, i ≠ x ∧ (∀ z ∈ K, z ≠ x → i ≤ z) ∧ (∀ z ∈ E, v z < v i) ∧
    ∃ l ∈ K, l ≠ x ∧ (∀ z ∈ K, z ≠ x → z ≤ l) ∧ v i < v l := by
  obtain ⟨a,ha,fa,high,c,hc,d,hd,cd,vac,vad,fd,fc⟩ := A.left
  have n : a ≠ x := by
    rintro rfl
    have u : d ≠ a := by rintro rfl; exact lt_irrefl _ vad
    exact vad.not_ge (greatest d u).le
  refine ⟨a,ha,n,fun z hz _ => fa z hz,high,?_⟩
  by_cases e : d = x
  · subst x
    exact ⟨c,hc,cd.ne,fc,vac⟩
  · exact ⟨d,hd,e,fun z hz _ => fd z hz,vad⟩

/-- E is the core without the optional peak. The maximum m is either
in K or the optional peak. In the latter case at least one selected
core letter precedes m. -/
structure Division (K E : Set I) (m : I) (v : I → ℕ) : Prop where
  anchor : Anchors K E v
  greatest : ∀ z, z ≠ m → v z < v m
  separate : ∀ x ∈ K, ∀ y ∈ E, x < y
  cover : ∀ x, x ≠ m → x ∈ K ∨ x ∈ E
  omitted : m ∉ E
  outside : m ∉ K → ∃ x ∈ E, x < m
  present : E.Nonempty
  interval : ∀ z ∈ K, ∀ x ∈ E, ∀ y ∈ E, v x < v z → v y < v z

theorem max_unique (A : Division K E m v) (B : Division K' E' m' v')
    (p : Pattern Set.univ v v') : m = m' := by
  by_contra h
  exact (B.greatest m h).not_ge ((p (Set.mem_univ m') (Set.mem_univ m)).mp
    (A.greatest m' (Ne.symm h))).le

theorem residual_subset (A : Division K E m v) (B : Division K' E' m v')
    (p : Pattern Set.univ v v') {z} (hz : z ∈ K) (ne : z ≠ m) : z ∈ K' := by
  by_contra h
  have hz' := (B.cover z ne).resolve_left h
  obtain ⟨f,hf,fn,first,high,l,hl,ln,last,inc⟩ := anchors_survive A.anchor m A.greatest
  obtain ⟨g,hg,gn,_⟩ := anchors_survive B.anchor m B.greatest
  have hf' : f ∈ K' := by
    refine (B.cover f fn).resolve_right fun t => ?_
    have gf := B.separate g hg f t
    rcases A.cover g gn with a|b
    · exact gf.not_ge (first g a gn)
    · exact gf.not_ge (A.separate f hf g b).le
  have hl' : l ∈ E' := (B.cover l ln).resolve_left fun t =>
    (B.separate l t z hz').not_ge (last z hz ne)
  obtain ⟨e,he⟩ := A.present
  have he' : e ∈ E' := by
    have en : e ≠ m := by rintro rfl; exact A.omitted he
    exact (B.cover e en).resolve_left fun t =>
      (B.separate e t z hz').not_ge (A.separate z hz e he).le
  have il := (p (Set.mem_univ f) (Set.mem_univ l)).mp inc
  have ie := (p (Set.mem_univ e) (Set.mem_univ f)).mp (high _ he)
  exact il.not_ge (B.interval f hf' e he' l hl' ie).le

theorem prefix_subset (A : Division K E m v) (B : Division K' E' m v')
    (p : Pattern Set.univ v v') : K ⊆ K' := by
  intro z hz
  by_cases e : z = m
  · subst z
    by_contra h
    obtain ⟨x,hx,lt⟩ := B.outside h
    rcases A.cover x lt.ne with a|b
    · have sub := residual_subset A B p a lt.ne
      exact lt_irrefl _ (B.separate x sub x hx)
    · exact lt.not_ge (A.separate m hz x b).le
  · exact residual_subset A B p hz e

theorem prefix_core_eq (A : Division K E m v) (B : Division K' E' m' v')
    (p : Pattern Set.univ v v') : K = K' ∧ E = E' ∧ m = m' := by
  have me := max_unique A B p
  subst m'
  have ke := Set.Subset.antisymm (prefix_subset A B p) (prefix_subset B A (pattern_symm p))
  subst K'
  refine ⟨rfl,?_,rfl⟩
  ext x
  have a (z : I) (h : z ∈ E) : z ≠ m := by rintro rfl; exact A.omitted h
  have b (z : I) (h : z ∈ E') : z ≠ m := by rintro rfl; exact B.omitted h
  constructor
  · intro h
    exact (B.cover _ (a x h)).resolve_left fun t => lt_irrefl _ (A.separate _ t _ h)
  · intro h
    exact (A.cover _ (b x h)).resolve_left fun t => lt_irrefl _ (B.separate _ t _ h)

variable {α β : Type} [LinearOrder α] [LinearOrder β]
variable {u u' : I → α} {w w' : I → β}

/-- A row-major primary order u and column-major secondary order w.
Every active boundary is witnessed by one inverted pair. An optional
last column with no selection creates no required boundary. -/
structure Axis (S : Set I) (r c : I → ℕ) (u : I → α) (w : I → β) : Prop where
  pos : ∀ ⦃x y⦄, x ∈ S → y ∈ S → (u x < u y ↔ r x < r y ∨ r x = r y ∧ c x < c y)
  val : ∀ ⦃x y⦄, x ∈ S → y ∈ S → (w x < w y ↔ c x < c y ∨ c x = c y ∧ r x < r y)
  descent : ∀ z ∈ S, ∀ t, t < r z →
    ∃ x ∈ S, ∃ y ∈ S, r x = t ∧ r y = t+1 ∧ c y < c x

omit [LinearOrder I] in
theorem axis_le (A : Axis S r c u w) (B : Axis S r' c' u' w')
    (seq : ∀ ⦃x y⦄, x ∈ S → y ∈ S → u x < u y → u' x < u' y)
    (val : ∀ ⦃x y⦄, x ∈ S → y ∈ S → w x < w y → w' x < w' y)
    {i} (hi : i ∈ S) : r i ≤ r' i := by
  suffices ∀ t, ∀ z ∈ S, t ≤ r z → t ≤ r' z from this _ _ hi le_rfl
  intro t
  induction t with
  | zero => exact fun _ _ _ => Nat.zero_le _
  | succ t ih =>
    intro z hz h
    obtain ⟨x,hx,y,hy,ex,ey,lt⟩ := A.descent z hz t h
    have rise (i) (s : i ∈ S) (e : r x < r i) (d : c i < c x) : t < r' i := by
      have uv := seq hx s ((A.pos hx s).mpr (Or.inl e))
      have vu := val s hx ((A.val s hx).mpr (Or.inl d))
      have r1 := (B.pos hx s).mp uv
      have r2 := (B.val s hx).mp vu
      have := ih _ hx ex.ge
      omega
    by_cases low : c z < c x
    · exact rise z hz (by omega) low
    · have t1 := rise _ hy (by omega) lt
      have yz : u y < u z := by
        apply (A.pos hy hz).mpr
        omega
      have := (B.pos hy hz).mp (seq hy hz yz)
      omega

/-- seg x is the ordinal of the low slot, which comes immediately before
its own nonempty high segment. No permutation order on low slots is assumed.
The segment map may split a single row into arbitrarily many segments. -/
structure Header (K E H : Set I) (m : I) (v r c seg : I → ℕ) (slot : ℕ → ℕ → ℕ) : Prop where
  div : Division K E m v
  high : ∀ x, x ∈ H ↔ x ∈ K ∧ ∀ z ∈ E, v z < v x
  rows : Axis H r c id v
  cols : Axis H c r v id
  precedes : ∀ x ∈ K, x ∉ H → ∀ y ∈ H, (x < y ↔ seg x ≤ slot (r y) (c y))
  witnessed : ∀ x ∈ K, x ∉ H → ∃ y ∈ H, seg x = slot (r y) (c y)

variable {seg seg' : I → ℕ} {slot : ℕ → ℕ → ℕ}

theorem high_eq (A : Header K E H m v r c seg slot)
    (B : Header K' E' H' m' v' r' c' seg' slot)
    (p : Pattern Set.univ v v') : H = H' := by
  obtain ⟨e,g,_⟩ := prefix_core_eq A.div B.div p
  subst K' E'
  ext i
  rw [A.high,B.high]
  have eq (x y) := p (Set.mem_univ x) (Set.mem_univ y)
  simp only [eq]

theorem high_decode (A : Header K E H m v r c seg slot)
    (B : Header K' E' H' m' v' r' c' seg' slot)
    (p : Pattern Set.univ v v') {i} (hi : i ∈ H) :
    r i = r' i ∧ c i = c' i := by
  have e := high_eq A B p
  subst H'
  have f : ∀ ⦃x y⦄, x ∈ H → y ∈ H → v x < v y → v' x < v' y :=
    fun x y _ _ => (p (Set.mem_univ x) (Set.mem_univ y)).mp
  have g : ∀ ⦃x y⦄, x ∈ H → y ∈ H → v' x < v' y → v x < v y :=
    fun x y _ _ => (p (Set.mem_univ x) (Set.mem_univ y)).mpr
  exact ⟨le_antisymm (axis_le A.rows B.rows (fun _ _ _ _ z => z) f hi)
      (axis_le B.rows A.rows (fun _ _ _ _ z => z) g hi),
    le_antisymm (axis_le A.cols B.cols f (fun _ _ _ _ z => z) hi)
      (axis_le B.cols A.cols g (fun _ _ _ _ z => z) hi)⟩

theorem low_le (A : Header K E H m v r c seg slot)
    (B : Header K' E' H' m' v' r' c' seg' slot)
    (p : Pattern Set.univ v v') {i} (hi : i ∈ K) (ni : i ∉ H) :
    seg i ≤ seg' i := by
  have e := high_eq A B p
  have f := (prefix_core_eq A.div B.div p).1
  subst H' K'
  obtain ⟨y,hy,t⟩ := B.witnessed i hi ni
  have xy := (B.precedes i hi ni y hy).mpr t.le
  obtain ⟨u,z⟩ := high_decode A B p hy
  rw [t,← u,← z]
  exact (A.precedes i hi ni y hy).mp xy

theorem low_decode (A : Header K E H m v r c seg slot)
    (B : Header K' E' H' m' v' r' c' seg' slot)
    (p : Pattern Set.univ v v') {i} (hi : i ∈ K) (ni : i ∉ H) :
    seg i = seg' i := by
  have e := high_eq A B p
  have f := (prefix_core_eq A.div B.div p).1
  subst H' K'
  exact le_antisymm (low_le A B p hi ni) (low_le B A (pattern_symm p) hi ni)

variable {j k q D : ℕ} {height : ℕ → ℕ} {b b' : I → ℕ}

/-- The realized U-prefix or the isolated C-suffix is an ordered direct
sum without interleaved exceptional blocks. -/
structure Strip (S : Set I) (k q : ℕ) (height : ℕ → ℕ)
    (b r c v : I → ℕ) : Prop where
  bound : ∀ ⦃x⦄, x ∈ S → b x < k
  pos : ∀ ⦃x y⦄, x ∈ S → y ∈ S → b x < b y → x < y
  clean : ∀ ⦃x y⦄, x ∈ S → y ∈ S → b x < b y → v x < v y
  grid : ∀ t, t < k → Grid {x | x ∈ S ∧ b x = t} (height t) q r c v

theorem strip_no_growth (A : Strip S k q height b r c v)
    (B : Strip S k q height b' r' c' v') (p : Pattern S v v')
    {x y : I} (hx : x ∈ S) (hy : y ∈ S) (e : b x = b y) : ¬ b' x < b' y := by
  intro lt
  apply no_split (A.grid _ (A.bound hx)) (fun z => b' z ≤ b' x)
    ⟨x,⟨hx,rfl⟩,le_rfl⟩ ⟨y,⟨hy,e.symm⟩,lt.not_ge⟩
  · intro a ha d hd f g
    exact B.pos ha.1 hd.1 (by omega)
  · intro a ha d hd f g
    exact (p ha.1 hd.1).mpr (B.clean ha.1 hd.1 (by omega))

theorem strip_le (A : Strip S k q height b r c v)
    (B : Strip S k q height b' r' c' v') (p : Pattern S v v')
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
    · exact (strip_no_growth B A (pattern_symm p) hx hz w a).elim
    · exact (h.not_ge (B.pos hz hx w).le).elim

theorem strip_recovery (A : Strip S k q height b r c v)
    (B : Strip S k q height b' r' c' v') (p : Pattern S v v')
    {i : I} (hi : i ∈ S) : b i = b' i ∧ r i = r' i ∧ c i = c' i := by
  have e {x : I} (h : x ∈ S) : b x = b' x :=
    le_antisymm (strip_le A B p h) (strip_le B A (pattern_symm p) h)
  refine ⟨e hi,?_⟩
  have h : {x | x ∈ S ∧ b' x = b i} = {x | x ∈ S ∧ b x = b i} := by
    ext x
    by_cases hx : x ∈ S
    · simp [hx,e hx]
    · simp [hx]
  have y := B.grid _ (A.bound hi)
  rw [h] at y
  exact recover_cell (A.grid _ (A.bound hi)) y (fun _ _ hx hz => p hx.1 hz.1) ⟨hi,rfl⟩

inductive Tag where
  | high (i j : ℕ)
  | low (seg : ℕ)
  | core (b r c : ℕ)
  | peak
  deriving DecidableEq

open scoped Classical
noncomputable def tag (K E H : Set I) (b r c seg : I → ℕ) (x : I) : Tag :=
  if x ∈ K then
    if x ∈ H then .high (r x) (c x) else .low (seg x)
  else if x ∈ E then .core (b x) (r x) (c x) else .peak

def Core (full : Bool) (S : Set I) (j k q D : ℕ) (height : ℕ → ℕ)
    (b r c v : I → ℕ) : Prop :=
  if full then Layout S j k q D height b r c v
  else Strip S k q height b r c v

variable [Fintype I] {full : Bool}

theorem history_recovery (A : Header K E H m v r c seg slot)
    (B : Header K' E' H' m' v' r' c' seg' slot)
    (s : Core full E j k q D height b r c v)
    (t : Core full E' j k q D height b' r' c' v')
    (p : Pattern Set.univ v v') : tag K E H b r c seg = tag K' E' H' b' r' c' seg' := by
  obtain ⟨ke,ee,me⟩ := prefix_core_eq A.div B.div p
  have he := high_eq A B p
  subst K' E' m' H'
  funext i
  by_cases h : i ∈ K
  · by_cases u : i ∈ H
    · obtain ⟨x,y⟩ := high_decode A B p u
      simp [tag,h,u,x,y]
    · simp [tag,h,u,low_decode A B p h u]
  · by_cases g : i ∈ E
    · have u : Pattern E v v' := fun _ _ _ _ => p (Set.mem_univ _) (Set.mem_univ _)
      obtain ⟨e,x,y⟩ : b i = b' i ∧ r i = r' i ∧ c i = c' i := by
        cases full
        · exact strip_recovery (k:=k) (q:=q) (height:=height) (b:=b) (b':=b') s t u g
        · exact global_recovery (j:=j) (k:=k) (q:=q) (D:=D) (height:=height)
            (b:=b) (b':=b') s t u g
      simp [tag,h,g,e,x,y]
    · simp [tag,h,g]

def Realizes (full : Bool) (j k q D : ℕ) (height : ℕ → ℕ)
    (slot : ℕ → ℕ → ℕ) {z : ℕ} (v : Fin z → ℕ) (U : Finset Tag) : Prop :=
  ∃ (K E H : Set (Fin z)) (m : Fin z) (b r c seg : Fin z → ℕ),
    Header K E H m v r c seg slot ∧ Core full E j k q D height b r c v ∧
    ∀ x, x ∈ U ↔ ∃ i, tag K E H b r c seg i = x

theorem realizes_unique {z z' : ℕ} {v : Fin z → ℕ} {v' : Fin z' → ℕ}
    {U U' : Finset Tag} (A : Realizes full j k q D height slot v U)
    (B : Realizes full j k q D height slot v' U')
    (lengths : z = z')
    (h : ∀ i t : ℕ, ∀ hi : i < z, ∀ ht : t < z,
      v ⟨i,hi⟩ < v ⟨t,ht⟩ ↔ v' ⟨i,lengths ▸ hi⟩ < v' ⟨t,lengths ▸ ht⟩) : U = U' := by
  subst z'
  have pat : Pattern Set.univ v v' := by
    rintro ⟨i,hi⟩ ⟨t,ht⟩ _ _
    exact h i t hi ht
  obtain ⟨K,E,H,m,b,r,c,seg,fst,s,mask⟩ := A
  obtain ⟨K',E',H',m',b',r',c',seg',snd,t,mask'⟩ := B
  have e := history_recovery fst snd s t pat
  ext x
  rw [mask,mask',e]

/-- Both full restrictions and isolated K U prefixes have injective
pattern encodings on every family of masks with the stated witnesses. -/
theorem pattern_count (F : List ℕ → List ℕ)
    (sound : ∀ x y, F x = F y → SamePattern x y)
    (π : List ℕ) (good : Finset (Finset Tag))
    (word : Finset Tag → List ℕ)
    (sub : ∀ U ∈ good, word U ∈ π.sublists)
    (rep : ∀ U ∈ good, Realizes full j k q D height slot (word U).get U) :
    good.card ≤ (π.sublists.toFinset.image F).card := by
  refine card_le_card_of_injOn (fun U => F (word U)) ?_ ?_
  · intro U hU
    exact mem_image.mpr ⟨word U,List.mem_toFinset.mpr (sub U hU),rfl⟩
  · intro U hU V hV eq
    obtain ⟨e,h⟩ := sound (word U) (word V) eq
    exact realizes_unique (rep _ hU) (rep _ hV) e h

/- Full columns meet both ends. A partial column with no more than half
the height needs no hit condition, while a taller one need only meet the
top third. This proves every required inverse descent. -/
omit [LinearOrder I] [Fintype I] in
theorem residual_descent {s w d : ℕ}
    (size : 6 ≤ s) (bound : ∀ x ∈ H, c x ≤ w)
    (partialCol : ∀ x ∈ H, c x = w → r x < d)
    (top : ∀ a < w, ∃ x ∈ H, c x = a ∧ r x < s/3)
    (bottom : ∀ a < w, ∃ x ∈ H, c x = a ∧ s-s/3 ≤ r x)
    (tall : s/2 < d → ∃ x ∈ H, c x = w ∧ r x < s/3)
    (z) (hz : z ∈ H) (t) (lt : t < c z) :
    ∃ x ∈ H, ∃ y ∈ H, c x = t ∧ c y = t+1 ∧ r y < r x := by
  have bz := bound z hz
  obtain ⟨x,hx,cx,rx⟩ := bottom t (by omega)
  by_cases h : t+1 < w
  · obtain ⟨y,hy,cy,ry⟩ := top _ h
    exact ⟨x,hx,y,hy,cx,cy,by omega⟩
  · by_cases v : s/2 < d
    · obtain ⟨y,hy,cy,ry⟩ := tall v
      exact ⟨x,hx,y,hy,cx,by omega,by omega⟩
    · have rz := partialCol z hz (by omega)
      exact ⟨x,hx,z,hz,cx,by omega,by omega⟩

omit [LinearOrder I] [Fintype I] in
theorem row_descent {s g : ℕ}
    (bound : ∀ x ∈ H, r x < s)
    (left : ∀ a < s, ∃ x ∈ H, r x = a ∧ c x < g)
    (right : ∀ a < s, ∃ x ∈ H, r x = a ∧ g ≤ c x)
    (z) (hz : z ∈ H) (t) (lt : t < r z) :
    ∃ x ∈ H, ∃ y ∈ H, r x = t ∧ r y = t+1 ∧ c y < c x := by
  have bz := bound z hz
  obtain ⟨x,hx,cx,rx⟩ := right t (by omega)
  obtain ⟨y,hy,cy,ry⟩ := left (t+1) (by omega)
  exact ⟨x,hx,y,hy,cx,cy,by omega⟩

/-- The last segment contains no low letter. Its predecessor can contain
a low letter, but that letter occurs before all highs of that segment.
A single selected high per segment is sufficient. -/
structure Segments (K H : Set I) (seg : I → ℕ) (total : ℕ) : Prop where
  size : 2 ≤ total
  sub : H ⊆ K
  bound : ∀ x ∈ K, seg x < total
  order : ∀ x ∈ K, ∀ y ∈ K, seg x < seg y → x < y
  front : ∀ x ∈ K, seg x = 0 → x ∈ H
  back : ∀ x ∈ K, seg x = total-1 → x ∈ H
  lowBefore : ∀ x ∈ K, x ∉ H → ∀ y ∈ H, seg x = seg y → x < y
  hit : ∀ t < total, ∃ y ∈ H, seg y = t

variable {total : ℕ}

omit [Fintype I] in
theorem segment_order (A : Segments K H seg total)
    (label : ∀ y ∈ H, seg y = slot (r y) (c y))
    (x) (hx : x ∈ K) (nx : x ∉ H) (y) (hy : y ∈ H) :
    x < y ↔ seg x ≤ slot (r y) (c y) := by
  rw [← label y hy]
  constructor
  · intro h
    exact le_of_not_gt fun e => h.not_ge (A.order y (A.sub hy) x hx e).le
  · intro h
    rcases h.eq_or_lt with e|lt
    · exact A.lowBefore x hx nx y hy e
    · exact A.order x hx y (A.sub hy) lt

omit [Fintype I] in
theorem segment_witness (A : Segments K H seg total)
    (label : ∀ y ∈ H, seg y = slot (r y) (c y))
    (x) (hx : x ∈ K) :
    ∃ y ∈ H, seg x = slot (r y) (c y) := by
  obtain ⟨y,hy,e⟩ := A.hit _ (A.bound _ hx)
  exact ⟨y,hy,e.symm.trans (label y hy)⟩

theorem segment_anchors (A : Segments K H seg total)
    (high : ∀ x ∈ H, ∀ y ∈ E, v y < v x)
    (edges : ∀ x ∈ H, seg x = 0 → ∀ y ∈ H, total ≤ seg y + 2 → v x < v y) :
    Anchors K E v := by
  let U := univ.filter fun x => x ∈ K
  have u (i) : i ∈ U ↔ i ∈ K := by simp [U]
  have hsize := A.size
  obtain ⟨f,hf,ef⟩ := A.hit 0 (by omega)
  obtain ⟨g,hg,eg⟩ := A.hit (total-1) (by omega)
  obtain ⟨z,hz,ez⟩ := A.hit (total-2) (by omega)
  have hn : U.Nonempty := ⟨f,(u f).mpr (A.sub hf)⟩
  let a := U.min' hn
  let d := U.max' hn
  have ha := (u a).mp (min'_mem U hn)
  have hd := (u d).mp (max'_mem U hn)
  have left (x) (hx : x ∈ K) : a ≤ x := min'_le U x ((u x).mpr hx)
  have right (x) (hx : x ∈ K) : x ≤ d := le_max' U x ((u x).mpr hx)
  have ea : seg a = 0 := by
    by_contra h
    exact (left f (A.sub hf)).not_gt (A.order f (A.sub hf) a ha (by omega))
  have ed : seg d = total-1 := by
    have := A.bound d hd
    by_contra h
    exact (right g (A.sub hg)).not_gt (A.order d hd g (A.sub hg) (by omega))
  have zd : z ≠ d := by intro h; rw [h] at ez; omega
  have nn : (U.erase d).Nonempty :=
    ⟨z,mem_erase.mpr ⟨zd,(u z).mpr (A.sub hz)⟩⟩
  let l := (U.erase d).max' nn
  have hl : l ∈ U.erase d := max'_mem _ nn
  have hlk : l ∈ K := (u l).mp (mem_erase.mp hl).2
  have last (x) (hx : x ∈ K) (ne : x ≠ d) : x ≤ l :=
    le_max' _ x (mem_erase.mpr ⟨ne,(u x).mpr hx⟩)
  have el : total-2 ≤ seg l := by
    by_contra! h
    exact (last z (A.sub hz) zd).not_gt (A.order _ hlk z (A.sub hz) (by omega))
  have hhi : l ∈ H := by
    by_contra nx
    have top := A.bound l hlk
    have lo : seg l ≠ total-1 := fun h => nx (A.back _ hlk h)
    exact (last z (A.sub hz) zd).not_gt (A.lowBefore _ hlk nx z hz (by omega))
  have hha := A.front a ha ea
  exact ⟨a,ha,left,high a hha,l,hlk,d,hd,
    (right _ hlk).lt_of_ne (mem_erase.mp hl).1,
    edges a hha ea l hhi (by omega),
    edges a hha ea d (A.back d hd ed) (by omega),right,last⟩

def slot4 (g i h : ℕ) : ℕ := 4*i + min 3 (h/g)

omit [Fintype I] [LinearOrder I] in
theorem four_edges {s g : ℕ} (_gs : 0 < g)
    (rows : ∀ x ∈ H, r x < s)
    (label : ∀ x ∈ H, seg x = slot4 g (r x) (c x))
    (inc : ∀ x ∈ H, ∀ y ∈ H, c x < c y → v x < v y)
    (x) (hx : x ∈ H) (zero : seg x = 0)
    (y) (hy : y ∈ H) (endseg : 4*s ≤ seg y + 2) : v x < v y := by
  have a := label x hx
  have b := label y hy
  unfold slot4 at a b
  have e := rows y hy
  have lt : c x/g < c y/g := by omega
  apply inc _ hx _ hy
  exact lt_of_not_ge fun w => lt.not_ge (Nat.div_le_div_right w)

end HistoryAudit

#print axioms HistoryAudit.anchors_survive
#print axioms HistoryAudit.max_unique
#print axioms HistoryAudit.residual_subset
#print axioms HistoryAudit.prefix_subset
#print axioms HistoryAudit.prefix_core_eq
#print axioms HistoryAudit.axis_le
#print axioms HistoryAudit.high_eq
#print axioms HistoryAudit.high_decode
#print axioms HistoryAudit.low_le
#print axioms HistoryAudit.low_decode
#print axioms HistoryAudit.strip_no_growth
#print axioms HistoryAudit.strip_le
#print axioms HistoryAudit.strip_recovery
#print axioms HistoryAudit.history_recovery
#print axioms HistoryAudit.realizes_unique
#print axioms HistoryAudit.pattern_count
#print axioms HistoryAudit.residual_descent
#print axioms HistoryAudit.row_descent
#print axioms HistoryAudit.segment_order
#print axioms HistoryAudit.segment_witness
#print axioms HistoryAudit.segment_anchors
#print axioms HistoryAudit.four_edges
