-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 snowmanonice
import OMAReductions.R_oeis_a371823_R2_H2_R2
open OMA.S_oeis_a371823 (SamePattern)
open OMA.R_oeis_a371823_R2_H2_R2 (get_iff peak_erase)
open Finset
open scoped Classical

-- Conditional estimates for arbitrary cuts, without a greedy-row hypothesis.
namespace MarkedSurplus

structure Board where
  m : ℕ
  D : ℕ
  A₀ : List ℕ
  T : List ℕ
  V : List ℕ
  Q : List ℕ
  C : List ℕ
  L : Finset ℕ
  H : Finset ℕ
  ht : T.length = 68*D
  hv : V.length = D
  hq : Q.length = 65*D
  nd : (A₀ ++ T).Nodup
  top : ∀ x ∈ (A₀ ++ T) ++ ((V ++ Q) ++ C), x < m
  vt : ∀ x ∈ V, ∀ t ∈ T, x < t
  ct : ∀ x ∈ C, ∀ t ∈ T, x < t
  tq : ∀ t ∈ T, ∀ x ∈ Q, t < x
  sizeL : L.card = 69*D
  sizeH : H.card = 132*D
  subL : L ⊆ (A₀ ++ T).toFinset
  subH : H ⊆ (A₀ ++ T).toFinset
  low : ∀ v ∈ V, ∀ x ∈ A₀ ++ T, x < v → x ∈ L
  mid : ∀ c ∈ C, ∀ x ∈ H, x < c

def Board.A (b : Board) := b.A₀ ++ b.T
def Board.J (b : Board) := b.V ++ b.Q
def Board.old (b : Board) := b.A ++ b.m :: b.J
def Board.B (b : Board) := 2^(b.A.length+b.C.length)
def Board.X (b : Board) (F : List ℕ → List ℕ) :=
  (b.A ++ (b.J ++ b.C)).sublists.toFinset.image F
def Board.Y (b : Board) (F : List ℕ → List ℕ) :=
  (b.old ++ b.C).sublists.toFinset.image F
def Board.W (b : Board) (F : List ℕ → List ℕ) :=
  ((b.old.sublists.toFinset ×ˢ b.C.sublists.toFinset).filter
    fun p => F (p.1 ++ p.2) ∉ b.X F).image fun p => (F (p.1 ++ p.2), p.1.length)

structure Occ where
  a : List ℕ
  v : List ℕ
  q : List ℕ
  c : List ℕ

def Occ.tail (o : Occ) := (o.v ++ o.q) ++ o.c
def Occ.w (o : Occ) (m : ℕ) := o.a ++ (m :: o.tail)
def Occ.mark (o : Occ) := o.a.length + 1 + (o.v.length + o.q.length)
def Occ.ok (o : Occ) (b : Board) :=
  o.a.Sublist b.A ∧ o.v.Sublist b.V ∧ o.q.Sublist b.Q ∧ o.c.Sublist b.C
def Occ.good (o : Occ) (b : Board) :=
  ¬ o.a.Sublist b.A₀ ∧ (o.q = [] →
    (o.a.toFinset ∩ b.L).card < 49*b.D ∧ 49*b.D ≤ (o.a.toFinset ∩ b.H).card)
def Occ.tag (o : Occ) (b : Board) (F : List ℕ → List ℕ) := (F (o.w b.m),o.mark)

variable {b : Board} {o z : Occ}

theorem peak (h : o.ok b) : ∀ x ∈ o.a ++ o.tail, x < b.m := by
  intro x hx
  exact b.top x ((h.1.append ((h.2.1.append h.2.2.1).append h.2.2.2)).subset hx)

theorem get_mem {u : List ℕ} {i : ℕ} (h : i < u.length) : u.getD i 0 ∈ u := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem _

theorem last_T (h : o.ok b) (g : o.good b) :
    0 < o.a.length ∧ o.a.getD (o.a.length-1) 0 ∈ b.T := by
  obtain ⟨u,v,e,hu,hv⟩ := List.sublist_append_iff.mp (show o.a.Sublist (b.A₀ ++ b.T) from h.1)
  have vpos : 0 < v.length := by
    by_contra! vn
    have en : v = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero vn)
    exact g.1 (by rw [e,en,List.append_nil]; exact hu)
  rw [e,List.length_append,List.getD_append_right _ _ _ _ (by omega)]
  exact ⟨by omega,hv.subset (get_mem (by omega))⟩

theorem at_V (h : o.ok b) {i : ℕ} (v : i < o.v.length) :
    o.tail.getD i 0 ∈ b.V := by
  unfold Occ.tail
  rw [List.getD_append _ _ _ _ (by rw [List.length_append]; omega),
    List.getD_append _ _ _ _ v]
  exact h.2.1.subset (get_mem v)

theorem at_Q (h : o.ok b) {i : ℕ} (v : o.v.length ≤ i)
    (q : i < o.v.length + o.q.length) : o.tail.getD i 0 ∈ b.Q := by
  unfold Occ.tail
  rw [List.getD_append _ _ _ _ (by rw [List.length_append]; omega),
    List.getD_append_right _ _ _ _ v]
  exact h.2.2.1.subset (get_mem (by omega))

theorem at_C (h : o.ok b) {i : ℕ} (q : o.v.length + o.q.length ≤ i)
    (c : i < o.tail.length) : o.tail.getD i 0 ∈ b.C := by
  unfold Occ.tail at *
  simp only [List.length_append] at c
  rw [List.getD_append_right _ _ _ _ (by rw [List.length_append]; omega), List.length_append]
  exact h.2.2.2.subset (get_mem (by omega))

theorem q_positions (h : o.ok b) (g : o.good b) {i : ℕ} (hi : i < o.tail.length) :
    o.v.length ≤ i ∧ i < o.v.length+o.q.length ↔
      o.a.getD (o.a.length-1) 0 < o.tail.getD i 0 := by
  have ht := (last_T h g).2
  constructor
  · rintro ⟨l,r⟩
    exact b.tq _ ht _ (at_Q h l r)
  · intro e
    constructor
    · by_contra! v
      exact (b.vt _ (at_V h v) _ ht).not_ge e.le
    · by_contra! c
      exact (b.ct _ (at_C h c hi) _ ht).not_ge e.le

def below (o : Occ) (i : ℕ) :=
  (range o.a.length).filter fun j => o.a.getD j 0 < o.tail.getD i 0

theorem below_size (h : o.ok b) (i : ℕ) :
    (below o i).card =
      (o.a.toFinset.filter fun x => x < o.tail.getD i 0).card := by
  have nd : o.a.Nodup := h.1.nodup b.nd
  have eq : (below o i).image (fun j => o.a.getD j 0) =
      o.a.toFinset.filter fun x => x < o.tail.getD i 0 := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨r,l⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨List.mem_toFinset.mpr (get_mem (mem_range.mp r)),l⟩
    · intro hx
      obtain ⟨m,l⟩ := mem_filter.mp hx
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp m)
      have w := List.getD_eq_getElem o.a 0 hj
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_range.mpr hj,by rw [w]; exact l⟩,w⟩
  rw [← eq]
  symm
  apply card_image_of_injOn
  intro j hj k hk e
  have r := mem_range.mp (mem_filter.mp hj).1
  have s := mem_range.mp (mem_filter.mp hk).1
  change o.a.getD j 0 = o.a.getD k 0 at e
  rw [List.getD_eq_getElem o.a 0 r,List.getD_eq_getElem o.a 0 s] at e
  exact nd.getElem_inj_iff.mp e

theorem low_v (h : o.ok b) (g : o.good b) (q : o.q = []) {i : ℕ}
    (hi : i < o.v.length) : (below o i).card < 49*b.D := by
  rw [below_size h]
  apply lt_of_le_of_lt _ (g.2 q).1
  apply card_le_card
  intro x hx
  obtain ⟨u,v⟩ := mem_filter.mp hx
  exact mem_inter.mpr ⟨u,b.low _ (at_V h hi) x (h.1.subset (List.mem_toFinset.mp u)) v⟩

theorem high_c (h : o.ok b) (g : o.good b) (q : o.q = []) {i : ℕ}
    (hi : o.v.length + o.q.length ≤ i) (w : i < o.tail.length) :
    49*b.D ≤ (below o i).card := by
  rw [below_size h]
  apply ((g.2 q).2).trans
  apply card_le_card
  intro x hx
  obtain ⟨u,v⟩ := mem_inter.mp hx
  exact mem_filter.mpr ⟨u,b.mid _ (at_C h hi w) x v⟩

/-- Compare the selected prefix and suffix after erasing the common peak. -/
theorem shared (ho : o.ok b) (hz : z.ok b)
    (same : SamePattern (o.w b.m) (z.w b.m)) :
    o.a.length = z.a.length ∧ o.tail.length = z.tail.length ∧
    ∀ i, i < o.tail.length → ∀ j, j < o.a.length →
      (o.a.getD j 0 < o.tail.getD i 0 ↔ z.a.getD j 0 < z.tail.getD i 0) := by
  obtain ⟨eq,e⟩ := peak_erase (peak ho) (peak hz) same
  obtain ⟨w,cmp⟩ := get_iff.mp eq
  simp only [List.length_append] at w
  refine ⟨e,by omega,?_⟩
  intro i hi j hj
  have x := cmp j (o.a.length+i) (by rw [List.length_append]; omega)
    (by rw [List.length_append]; omega)
  rw [List.getD_append o.a _ _ j hj,List.getD_append z.a _ _ j (by omega),
    List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega),
    show o.a.length + i - o.a.length = i by omega,show o.a.length+i-z.a.length = i by omega] at x
  exact x

/-- The T letter marks every Q position. With no Q, the 49D comparison
threshold separates V from C. -/
theorem mark_le (ho : o.ok b) (hz : z.ok b)
    (go : o.good b) (gz : z.good b) (same : SamePattern (o.w b.m) (z.w b.m)) :
    o.mark ≤ z.mark := by
  obtain ⟨la,lt,cmp⟩ := shared ho hz same
  have pos := (last_T ho go).1
  have qcmp (i : ℕ) (hi : i < o.tail.length) :
      (o.v.length ≤ i ∧ i < o.v.length+o.q.length) ↔
      (z.v.length ≤ i ∧ i < z.v.length+z.q.length) := by
    rw [q_positions ho go hi,q_positions hz gz (by omega),cmp i hi _ (by omega),la]
  have cv : o.v.length+o.q.length ≤ o.tail.length := by
    simp [Occ.tail]
  have dz : z.v.length+z.q.length ≤ z.tail.length := by
    simp [Occ.tail]
  unfold Occ.mark
  by_contra! e
  have q0 : o.q.length = 0 := by
    by_contra! u
    obtain ⟨_,hh⟩ := (qcmp (o.v.length+o.q.length-1) (by omega)).mp ⟨by omega,by omega⟩
    omega
  have q1 : z.q.length = 0 := by
    by_contra! u
    obtain ⟨h,l⟩ := (qcmp z.v.length (by omega)).mpr ⟨by omega,by omega⟩
    omega
  have bc : below o z.v.length = below z z.v.length := by
    unfold below
    rw [← la]
    apply filter_congr
    intro i hi
    exact cmp _ (by omega) i (mem_range.mp hi)
  have small := low_v ho go (List.length_eq_zero_iff.mp q0) (i:=z.v.length) (by omega)
  have large := high_c hz gz (List.length_eq_zero_iff.mp q1) (i:=z.v.length)
    (by omega) (by omega)
  rw [bc] at small
  exact small.not_ge large

theorem mark_unique {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    (ho : o.ok b) (hz : z.ok b) (go : o.good b) (gz : z.good b)
    (e : F (o.w b.m) = F (z.w b.m)) : o.mark = z.mark :=
  le_antisymm (mark_le ho hz go gz ((hf _ _).mp e)) (mark_le hz ho gz go ((hf _ _).mp e.symm))

def sub (a : List ℕ) := a.sublists.toFinset

@[simp] theorem mem_sub {a A : List ℕ} : a ∈ sub A ↔ a.Sublist A := by
  simp [sub,List.mem_sublists]

theorem card_sub (a : List ℕ) : (sub a).card ≤ 2^a.length :=
  (List.toFinset_card_le _).trans (List.length_sublists a).le

noncomputable def box (U V Q C : Finset (List ℕ)) : Finset Occ :=
  (U ×ˢ V ×ˢ Q ×ˢ C).image fun z => ⟨z.1,z.2.1,z.2.2.1,z.2.2.2⟩

theorem card_box (U V Q C : Finset (List ℕ)) :
    (box U V Q C).card ≤ U.card * (V.card * (Q.card * C.card)) := by
  unfold box
  exact card_image_le.trans (by simp only [card_product]; exact le_rfl)

theorem mem_box {U V Q C : Finset (List ℕ)} (a : o.a ∈ U)
    (v : o.v ∈ V) (q : o.q ∈ Q) (c : o.c ∈ C) : o ∈ box U V Q C :=
  mem_image.mpr ⟨(o.a,o.v,o.q,o.c),
    mem_product.mpr ⟨a,mem_product.mpr ⟨v,mem_product.mpr ⟨q,c⟩⟩⟩,rfl⟩

noncomputable def goodTags (b : Board) (F : List ℕ → List ℕ) :=
  ((box (sub b.A) (sub b.V) (sub b.Q) (sub b.C)).filter
    fun o => o.ok b ∧ o.good b ∧ F (o.w b.m) ∉ b.X F).image (fun o => o.tag b F)

theorem good_count {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    (b : Board) : (goodTags b F).card ≤ (b.Y F \ b.X F).card := by
  apply card_le_card_of_injOn Prod.fst
  · intro t ht
    obtain ⟨o,ho,rfl⟩ := mem_image.mp ht
    obtain ⟨a,_,gx⟩ := (mem_filter.mp ho).2
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨o.w b.m,List.mem_toFinset.mpr
      (List.mem_sublists.mpr ?_),rfl⟩,gx⟩
    unfold Occ.w Occ.tail Board.old Board.J
    simp only [List.append_assoc,List.cons_append]
    exact a.1.append (List.Sublist.cons_cons _ (a.2.1.append (a.2.2.1.append a.2.2.2)))
  · intro s hs t ht e
    obtain ⟨o,ho,rfl⟩ := mem_image.mp hs
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    obtain ⟨a,g,_⟩ := (mem_filter.mp ho).2
    obtain ⟨v,j,_⟩ := (mem_filter.mp hz).2
    exact Prod.ext e (mark_unique hf a v g j e)

def upper (b : Board) :=
  (sub b.A).filter fun a => 49*b.D ≤ (a.toFinset ∩ b.L).card
def lower (b : Board) :=
  (sub b.A).filter fun a => (a.toFinset ∩ b.H).card < 49*b.D

noncomputable def exceptions (b : Board) :=
  box (sub b.A₀) (sub b.V) (sub b.Q) (sub b.C) ∪
    box (upper b ∪ lower b) (sub b.V) {[]} (sub b.C)

theorem split_occ {F : List ℕ → List ℕ} {b : Board} {s : List ℕ × ℕ}
    (h : s ∈ b.W F) : ∃ o : Occ, o.ok b ∧ F (o.w b.m) ∉ b.X F ∧ o.tag b F = s := by
  obtain ⟨⟨u,c⟩,mem,rfl⟩ := mem_image.mp h
  obtain ⟨m,absent⟩ := mem_filter.mp mem
  obtain ⟨x,y⟩ := mem_product.mp m
  have hu : u.Sublist (b.A ++ b.m :: b.J) := mem_sub.mp x
  have hc : c.Sublist b.C := mem_sub.mp y
  change F (u ++ c) ∉ b.X F at absent
  obtain ⟨a,j,rfl,ha,hj⟩ := List.sublist_append_iff.mp hu
  rcases List.sublist_cons_iff.mp hj with z|⟨t,rfl,ht⟩
  · apply (absent _).elim
    refine mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.mem_sublists.mpr
      (ha.append (z.append hc))),?_⟩
    rw [List.append_assoc]
  · obtain ⟨v,q,rfl,hv,hq⟩ := List.sublist_append_iff.mp (show t.Sublist (b.V ++ b.Q) from ht)
    refine ⟨⟨a,v,q,c⟩,⟨ha,hv,hq,hc⟩,?_,?_⟩
    · simpa only [Occ.w,Occ.tail,List.append_assoc,List.cons_append] using absent
    · simp only [Occ.tag,Occ.w,Occ.tail,Occ.mark,List.append_assoc,List.cons_append,
        List.length_append,List.length_cons,Prod.mk.injEq,true_and]
      omega

theorem cover (b : Board) (F : List ℕ → List ℕ) :
    b.W F ⊆ goodTags b F ∪ (exceptions b).image (fun o => o.tag b F) := by
  intro s hs
  obtain ⟨o,h,x,rfl⟩ := split_occ hs
  obtain ⟨a,v,q,c⟩ := h
  by_cases g : o.good b
  · exact mem_union_left _ (mem_image.mpr ⟨o,mem_filter.mpr
      ⟨mem_box (mem_sub.mpr a) (mem_sub.mpr v) (mem_sub.mpr q) (mem_sub.mpr c),
        ⟨a,v,q,c⟩,g,x⟩,rfl⟩)
  refine mem_union_right _ (mem_image.mpr ⟨o,?_,rfl⟩)
  by_cases p : o.a.Sublist b.A₀
  · exact mem_union_left _ (mem_box (mem_sub.mpr p) (mem_sub.mpr v) (mem_sub.mpr q)
      (mem_sub.mpr c))
  have empty : o.q = [] := by
    by_contra ne
    exact g ⟨p,fun e => (ne e).elim⟩
  refine mem_union_right _ (mem_box ?_ (mem_sub.mpr v) (mem_singleton.mpr empty) (mem_sub.mpr c))
  by_cases z : 49*b.D ≤ (o.a.toFinset ∩ b.L).card
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_sub.mpr a,z⟩)
  · have lt : (o.a.toFinset ∩ b.H).card < 49*b.D := by
      by_contra! high
      exact g ⟨p,fun _ => ⟨Nat.lt_of_not_ge z,high⟩⟩
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sub.mpr a,lt⟩)

theorem surplus_le (b : Board) {F : List ℕ → List ℕ}
    (hf : ∀ x y, F x = F y ↔ SamePattern x y) :
    (b.W F).card ≤ (b.Y F \ b.X F).card + (exceptions b).card := by
  apply (card_le_card (cover b F)).trans
  exact (card_union_le _ _).trans (Nat.add_le_add (good_count hf b) card_image_le)

/-- A sublist of a list without repeats is recovered from its set of entries. -/
theorem recover {A a : List ℕ} (ha : A.Nodup) (s : a.Sublist A) :
    A.filter (fun x => decide (x ∈ a.toFinset)) = a := by
  let p := fun x => decide (x ∈ a.toFinset)
  have eq : a.filter p = a := List.filter_eq_self.mpr (by simp [p])
  have h := s.filter p
  rw [eq] at h
  apply (h.eq_of_length _).symm
  rw [← List.toFinset_card_of_nodup (s.nodup ha),
    ← List.toFinset_card_of_nodup (ha.filter p)]
  apply congrArg Finset.card
  ext x
  simp only [p,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun u => ⟨s.subset u,u⟩,fun u => u.2⟩

theorem tilted {L : Finset ℕ} (W : Finset (Finset ℕ)) (subsets : W ⊆ L.powerset)
    (u v z D : ℕ) (size : L.card = u*D) (hi : ∀ s ∈ W, v*D ≤ s.card)
    (cert : 2^z*3^u ≤ 2^u*2^v) :
    2^(z*D) * W.card ≤ 2^L.card := by
  have eq : (∑ s ∈ L.powerset, (2:ℕ)^s.card) = 3^L.card := by
    have h := prod_add (fun _ => (2:ℕ)) (fun _ => (1:ℕ)) L
    simpa only [prod_const,one_pow,mul_one,show (2:ℕ)+1=3 from rfl] using h.symm
  have tail : W.card * 2^(v*D) ≤ 3^L.card := by
    calc
      _ = ∑ _ ∈ W, (2:ℕ)^(v*D) := by rw [sum_const,nsmul_eq_mul,Nat.cast_id]
      _ ≤ ∑ s ∈ W, (2:ℕ)^s.card :=
        sum_le_sum fun s hs => Nat.pow_le_pow_right (by decide) (hi s hs)
      _ ≤ ∑ s ∈ L.powerset, (2:ℕ)^s.card :=
        sum_le_sum_of_subset_of_nonneg subsets (fun _ _ _ => Nat.zero_le _)
      _ = _ := eq
  rw [size] at tail ⊢
  have h := Nat.pow_le_pow_left cert D
  simp only [mul_pow,← pow_mul] at h
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (n:=v*D) (show 0 < 2 by decide))
  rw [mul_assoc]
  exact (Nat.mul_le_mul_left _ tail).trans h

/-- For a marked value set L remember either the chosen or the missing
part of L, together with all choices outside L. -/
theorem sliced {A : List ℕ} (nd : A.Nodup) (L : Finset ℕ) (le : L ⊆ A.toFinset)
    (W : Finset (List ℕ)) (s : ∀ a ∈ W, a.Sublist A)
    (rev : Bool) (u v z D : ℕ) (size : L.card = u*D)
    (hi : ∀ a ∈ W, v*D ≤ (if rev then L \ a.toFinset else a.toFinset ∩ L).card)
    (cert : 2^z*3^u ≤ 2^u*2^v) :
    2^(z*D) * W.card ≤ 2^A.length := by
  let inner (a : List ℕ) := if rev then L \ a.toFinset else a.toFinset ∩ L
  let outer (a : List ℕ) := a.toFinset \ L
  let U := L.powerset.filter fun t => v*D ≤ t.card
  let V := (A.toFinset \ L).powerset
  have bound : W.card ≤ U.card * V.card := by
    rw [← card_product]
    apply card_le_card_of_injOn (fun a => (inner a,outer a))
    · intro a ha
      refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr ?_,hi a ha⟩,mem_powerset.mpr ?_⟩
      · intro x hx
        cases rev <;> simp only [inner,Bool.false_eq_true,↓reduceIte,mem_inter,mem_sdiff] at hx
        · exact hx.2
        · exact hx.1
      · intro x hx
        obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨List.mem_toFinset.mpr ((s a ha).subset
          (List.mem_toFinset.mp hx1)),hx2⟩
    · intro a ha c hc eq
      have e : inner a = inner c := congrArg Prod.fst eq
      have f : outer a = outer c := congrArg Prod.snd eq
      have same : a.toFinset = c.toFinset := by
        ext x
        by_cases h : x ∈ L
        · have he : x ∈ inner a ↔ x ∈ inner c := by rw [e]
          cases rev
          · simpa [inner,h] using he
          · simpa [inner,h] using not_congr he
        · have he : x ∈ outer a ↔ x ∈ outer c := by rw [f]
          simpa [outer,h] using he
      exact (recover nd (s a ha)).symm.trans (by rw [same]; exact recover nd (s c hc))
  have count : 2^(z*D)*U.card ≤ 2^L.card :=
    tilted U (filter_subset _ _) u v z D size (fun _ h => (mem_filter.mp h).2) cert
  have power : V.card = 2^(A.toFinset \ L).card := card_powerset _
  have total : L.card + (A.toFinset \ L).card = A.length := by
    rw [add_comm,card_sdiff_add_card_eq_card le,List.toFinset_card_of_nodup nd]
  calc
    _ ≤ 2^(z*D) * (U.card * V.card) := Nat.mul_le_mul_left _ bound
    _ ≤ 2^L.card * V.card := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ count
    _ = _ := by rw [power,← pow_add,total]

theorem upper_bound (b : Board) : 2^(8*b.D) * (upper b).card ≤ 2^b.A.length := by
  refine sliced (A:=b.A) b.nd b.L b.subL _ (fun _ h => mem_sub.mp (mem_filter.mp h).1)
    false 69 49 8 b.D b.sizeL ?_ (by decide)
  intro a h
  exact (mem_filter.mp h).2

theorem lower_bound (b : Board) : 2^(5*b.D) * (lower b).card ≤ 2^b.A.length := by
  refine sliced (A:=b.A) b.nd b.H b.subH _ (fun _ h => mem_sub.mp (mem_filter.mp h).1)
    true 132 83 5 b.D b.sizeH ?_ (by decide)
  intro a h
  have x : (a.toFinset ∩ b.H).card < 49*b.D := (mem_filter.mp h).2
  have e : (b.H \ a.toFinset).card + (a.toFinset ∩ b.H).card = 132*b.D := by
    rw [← b.sizeH,← card_sdiff_add_card_eq_card (show b.H \ a.toFinset ⊆ b.H from sdiff_subset)]
    rw [sdiff_sdiff_self_left,inter_comm,add_comm]
  change 83*b.D ≤ (b.H \ a.toFinset).card
  omega

/-- Counting every marked pattern except one by a distinct failed *selection*
eliminates any factor involving the number of possible marker lengths. -/
theorem total_error (b : Board) :
    2^(7*b.D) * (exceptions b).card ≤
      (2^(5*b.D) + (1 + 2^(3*b.D))) * b.B := by
  let U := box (sub b.A₀) (sub b.V) (sub b.Q) (sub b.C)
  let W := box (upper b ∪ lower b) (sub b.V) {[]} (sub b.C)
  have a : U.card ≤ 2^b.A₀.length * (2^b.V.length * (2^b.Q.length * 2^b.C.length)) :=
    (card_box _ _ _ _).trans (Nat.mul_le_mul (card_sub _) (Nat.mul_le_mul
      (card_sub _) (Nat.mul_le_mul (card_sub _) (card_sub _))))
  have d : W.card ≤ ((upper b).card + (lower b).card) *
      (2^b.V.length * (1 * 2^b.C.length)) :=
    (card_box _ _ _ _).trans (Nat.mul_le_mul (card_union_le _ _)
      (Nat.mul_le_mul (card_sub _) (Nat.mul_le_mul (card_singleton _).le (card_sub _))))
  have u : 2^(7*b.D)*U.card ≤ 2^(5*b.D)*b.B := by
    apply (Nat.mul_le_mul_left _ a).trans
    unfold Board.B Board.A
    rw [List.length_append,b.ht,b.hv,b.hq]
    simp only [← pow_add]
    exact le_of_eq (by congr 1; omega)
  have w : 2^(7*b.D)*W.card ≤ (1 + 2^(3*b.D))*b.B := by
    apply (Nat.mul_le_mul_left _ d).trans
    rw [b.hv,one_mul,add_mul, mul_add,add_mul,one_mul]
    apply Nat.add_le_add
    · calc
        _ = (2^(8*b.D)*(upper b).card)*2^b.C.length := by
          rw [show 8*b.D = 7*b.D+b.D by omega,pow_add]
          ring
        _ ≤ _ := by
          unfold Board.B
          rw [pow_add]
          exact Nat.mul_le_mul_right _ (upper_bound b)
    · calc
        _ = 2^(3*b.D)*((2^(5*b.D)*(lower b).card)*2^b.C.length) := by
          rw [show 7*b.D = 2*b.D+5*b.D by omega,pow_add,
            show 3*b.D = 2*b.D+b.D by omega,pow_add]
          ring
        _ ≤ _ := by
          unfold Board.B
          rw [pow_add]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (lower_bound b))
  have le : (exceptions b).card ≤ U.card+W.card := card_union_le _ _
  apply (Nat.mul_le_mul_left _ le).trans
  rw [mul_add,add_mul]
  exact Nat.add_le_add u w

/-- The set W is defined using the actual old-word prefix and the new cut.
No injectivity is assumed for arbitrary sublists or for the pattern code. -/
theorem bound (b : Board) {F : List ℕ → List ℕ}
    (hf : ∀ x y, F x = F y ↔ SamePattern x y) :
    2^(7*b.D) * ((b.W F).card - (b.Y F \ b.X F).card) ≤
      (2^(5*b.D) + (1 + 2^(3*b.D))) * b.B := by
  have v := surplus_le b hf
  exact (Nat.mul_le_mul_left _ (show (b.W F).card - (b.Y F \ b.X F).card ≤
    (exceptions b).card by omega)).trans (total_error b)

theorem short_bound (b : Board) (pos : 0 < b.D) {F : List ℕ → List ℕ}
    (hf : ∀ x y, F x = F y ↔ SamePattern x y) :
    2^(2*b.D) * ((b.W F).card - (b.Y F \ b.X F).card) ≤ 2 * b.B := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=5*b.D) (show 0 < 2 by decide))
  rw [← mul_assoc,← pow_add,show 5*b.D+2*b.D=7*b.D by omega,← mul_assoc]
  apply (bound b hf).trans
  apply Nat.mul_le_mul_right
  have a : 1 ≤ (2:ℕ)^(3*b.D) := Nat.pow_pos (by decide)
  have d : (2:ℕ)^(3*b.D+1) ≤ 2^(5*b.D) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [pow_succ] at d
  omega

/-- Relation to the two actual filter cuts. -/
theorem old_cut (b : Board) :
    b.old.filter (· < b.m) = b.A ++ b.J ∧
      b.C.filter (· < b.m) = b.C ∧ (b.old ++ b.C).idxOf b.m = b.A.length := by
  have ma : ∀ x ∈ b.A, x < b.m := fun x hx => b.top x (List.mem_append_left _ hx)
  have mj : ∀ x ∈ b.J, x < b.m :=
    fun x hx => b.top x (List.mem_append_right _ (List.mem_append_left _ hx))
  have mc : ∀ x ∈ b.C, x < b.m :=
    fun x hx => b.top x (List.mem_append_right _ (List.mem_append_right _ hx))
  have ne : b.m ∉ b.A := fun h => (ma _ h).false
  refine ⟨?_,List.filter_eq_self.mpr (fun x hx => decide_eq_true (mc x hx)),?_⟩
  · unfold Board.old
    rw [List.filter_append,List.filter_cons_of_neg (by simp),
      List.filter_eq_self.mpr (fun x hx => decide_eq_true (ma x hx)),
      List.filter_eq_self.mpr (fun x hx => decide_eq_true (mj x hx))]
  · unfold Board.old
    rw [List.append_assoc,List.cons_append,List.idxOf_append_of_notMem ne,
      List.idxOf_cons_self,add_zero]

theorem base_subset (b : Board) (F : List ℕ → List ℕ) :
    b.X F ⊆ b.Y F ∩ ((b.A ++ b.J) ++ (b.m+1)::b.C).sublists.toFinset.image F := by
  intro x hx
  obtain ⟨s,h,rfl⟩ := mem_image.mp hx
  have le : s.Sublist (b.A ++ (b.J ++ b.C)) := mem_sub.mp h
  refine mem_inter.mpr
    ⟨mem_image.mpr ⟨s,mem_sub.mpr ?_,rfl⟩,mem_image.mpr ⟨s,mem_sub.mpr ?_,rfl⟩⟩
  · change s.Sublist ((b.A ++ b.m :: b.J) ++ b.C)
    rw [List.append_assoc,List.cons_append]
    exact le.middle b.m
  · rw [← List.append_assoc] at le
    exact le.middle (b.m+1)

theorem all_marked (b : Board) (F : List ℕ → List ℕ) :
    (b.Y F \ b.X F).card ≤ (b.W F).card := by
  have sub' : b.Y F \ b.X F ⊆ (b.W F).image Prod.fst := by
    intro t ht
    obtain ⟨v,h⟩ := mem_sdiff.mp ht
    obtain ⟨u,r,rfl⟩ := mem_image.mp v
    obtain ⟨x,y,rfl,hx,hy⟩ := List.sublist_append_iff.mp
      (show u.Sublist (b.old ++ b.C) from mem_sub.mp r)
    exact mem_image.mpr ⟨(F (x ++ y),x.length),mem_image.mpr ⟨(x,y),
      mem_filter.mpr ⟨mem_product.mpr ⟨mem_sub.mpr hx,mem_sub.mpr hy⟩,h⟩,rfl⟩,rfl⟩
  exact (card_le_card sub').trans card_image_le

/-- Platform H2's exact sets and power of two, with a separated board
instead of the unsupported assertion that a constructed word is greedy. -/
theorem platform_bound (b : Board) {F : List ℕ → List ℕ}
    (hf : ∀ x y, F x = F y ↔ SamePattern x y) :
    let m := b.m
    let a := b.old
    let c := b.C
    let l := a.filter (· < m)
    let r := c.filter (· < m)
    let X := (l++r).sublists.toFinset.image F
    let Y := (a++c).sublists.toFinset.image F
    let Z := (l++(m+1)::r).sublists.toFinset.image F
    let S := a.sublists.toFinset ×ˢ c.sublists.toFinset
    let W := (S.filter fun p => F (p.1++p.2) ∉ X).image fun p => (F (p.1++p.2), p.1.length)
    let B := 2 ^ ((l++r).length - Nat.dist l.length ((a++c).idxOf m))
    X ⊆ Y ∩ Z ∧ (Y \ X).card ≤ W.card ∧
      2^(7*b.D) * (W.card - (Y \ X).card) ≤
        (2^(5*b.D) + (1 + 2^(3*b.D))) * B := by
  obtain ⟨cut,tail,idx⟩ := old_cut b
  dsimp only
  rw [cut,tail,idx]
  have base : (b.A ++ b.J ++ b.C).length -
      Nat.dist (b.A ++ b.J).length b.A.length = b.A.length + b.C.length := by
    simp only [List.length_append,Nat.dist]
    omega
  rw [base,List.append_assoc b.A b.J b.C]
  exact ⟨base_subset b F,all_marked b F,bound b hf⟩

theorem platform_failure (b : Board) (hd : 0 < b.D) {F : List ℕ → List ℕ}
    (hf : ∀ x y, F x = F y ↔ SamePattern x y) :
    let m := b.m
    let a := b.old
    let c := b.C
    let l := a.filter (· < m)
    let r := c.filter (· < m)
    let X := (l++r).sublists.toFinset.image F
    let Y := (a++c).sublists.toFinset.image F
    let Z := (l++(m+1)::r).sublists.toFinset.image F
    let S := a.sublists.toFinset ×ˢ c.sublists.toFinset
    let W := (S.filter fun p => F (p.1++p.2) ∉ X).image fun p => (F (p.1++p.2), p.1.length)
    let B := 2 ^ ((l++r).length - Nat.dist l.length ((a++c).idxOf m))
    3 * B ≤ 2 * ((Y ∩ Z) \ X).card →
      2 * X.card + 2 * B + W.card < 2 * (Y ∩ Z).card + (Y \ X).card := by
  have k := platform_bound b hf
  dsimp only at k ⊢
  intro large
  have e := card_sdiff_add_card_eq_card k.1
  obtain ⟨cut,tail,idx⟩ := old_cut b
  have base : (b.A ++ b.J ++ b.C).length -
      Nat.dist (b.A ++ b.J).length b.A.length = b.A.length + b.C.length := by
    simp only [List.length_append,Nat.dist]
    omega
  rw [cut,tail,idx,base,List.append_assoc b.A b.J b.C] at large ⊢
  rw [cut,tail,List.append_assoc b.A b.J b.C] at e
  have h : 4 ≤ (2:ℕ)^(2*b.D) :=
    Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2 ≤ 2*b.D by omega)
  have low := (Nat.mul_le_mul_right _ h).trans (short_bound b hd hf)
  have pos : 0 < 2^(b.A.length+b.C.length) := Nat.pow_pos (by decide)
  unfold Board.B Board.W Board.X Board.Y at low
  omega

end MarkedSurplus

open OMA.S_oeis_a371823 (SamePattern)
open OMA.R_oeis_a371823_R2_H2_R2 (get_iff unpeak)
open Finset
open scoped Classical

-- Local audit of common patterns which may already occur after deletion.
namespace LostPrefix

def deck (F : List ℕ → List ℕ) (K : List ℕ) : Finset (List ℕ) :=
  K.sublists.toFinset.image F

theorem deck_card (F : List ℕ → List ℕ) (K : List ℕ) :
    (deck F K).card ≤ 2^K.length :=
  card_image_le.trans ((List.toFinset_card_le K.sublists).trans (List.length_sublists _).le)

theorem match_prefix {a c r s : List ℕ} (h : SamePattern (a ++ r) (c ++ s))
    (e : c.length = a.length) : SamePattern a c := by
  rw [get_iff] at h ⊢
  refine ⟨e.symm,?_⟩
  intro i j hi hj
  have w := h.2 i j (by rw [List.length_append]; omega)
    (by rw [List.length_append]; omega)
  rw [List.getD_append a r _ i hi,List.getD_append a r _ j hj,
    List.getD_append c s _ i (by omega),List.getD_append c s _ j (by omega)] at w
  exact w

/-- If the displayed x occurs in K, its entire prefix occurs there.
If x occurs in E, every earlier selected letter is below threshold t. -/
theorem split_prefix {K E u v : List ℕ} {t x : ℕ}
    (low : ∀ a ∈ E, a < t)
    (h : (u ++ x :: v).Sublist (K ++ E))
    (peak : ∀ a ∈ u ++ v, a < x) :
    u.Sublist K ∨ u.Sublist ((K.filter (· < t)) ++ E) := by
  obtain ⟨l,r,eq,hl,hr⟩ := List.sublist_append_iff.mp h
  by_cases left : u.length ≤ l.length
  · have e := congrArg (List.take u.length) eq
    rw [List.take_append_of_le_length (le_refl _),List.take_length,
        List.take_append_of_le_length left] at e
    exact Or.inl (e.symm ▸ (List.take_sublist u.length l).trans hl)
  · have len : u.length < (l ++ r).length := by rw [← eq]; simp
    have hx : x ∈ E := by
      have he := congrArg (fun w => List.getD w u.length 0) eq
      change (u ++ x :: v).getD u.length 0 = (l ++ r).getD u.length 0 at he
      rw [List.getD_append_right u _ _ _ (by omega),Nat.sub_self,
        List.getD_append_right l _ _ _ (by omega)] at he
      change x = r.getD (u.length-l.length) 0 at he
      rw [List.length_append] at len
      apply hr.subset
      rw [he,List.getD_eq_getElem _ _ (by omega)]
      exact List.getElem_mem _
    have le : u.Sublist (K ++ E) :=
      (List.sublist_append_left u (x::v)).trans h
    have f := le.filter (fun a => decide (a < t))
    have cu : u.filter (· < t) = u := List.filter_eq_self.mpr (by
      intro a ha
      exact decide_eq_true ((peak a (List.mem_append_left _ ha)).trans (low x hx)))
    have ce : E.filter (· < t) = E := List.filter_eq_self.mpr
      (fun a ha => decide_eq_true (low a ha))
    rw [cu,List.filter_append,ce] at f
    exact Or.inr f

def losses (F : List ℕ → List ℕ) (K E : List ℕ) (t : ℕ) :=
  deck F K ∪ deck F ((K.filter (· < t)) ++ E)

variable {F : List ℕ → List ℕ} {K E : List ℕ} {t : ℕ}

theorem swallowed {a s : List ℕ} {m : ℕ}
    (hf : ∀ x y, F x = F y ↔ SamePattern x y) (low : ∀ x ∈ E, x < t)
    (peak : ∀ x ∈ a ++ s, x < m)
    (hit : F (a ++ m :: s) ∈ deck F (K ++ E)) :
    F a ∈ losses F K E t := by
  obtain ⟨w,hw,he⟩ := mem_image.mp hit
  obtain ⟨u,v,x,eq,len,top,pt⟩ := unpeak peak ((hf _ _).mp he.symm)
  have same := ((hf _ _).mpr (match_prefix pt len)).symm
  have h : (u ++ x :: v).Sublist (K ++ E) := by
    rw [← eq]
    exact List.mem_sublists.mp (List.mem_toFinset.mp hw)
  rcases split_prefix low h top with hk|hr
  · exact mem_union_left _ (mem_image.mpr
      ⟨u,List.mem_toFinset.mpr (List.mem_sublists.mpr hk),same⟩)
  · exact mem_union_right _ (mem_image.mpr
      ⟨u,List.mem_toFinset.mpr (List.mem_sublists.mpr hr),same⟩)

theorem loss_card (F : List ℕ → List ℕ) (K E : List ℕ) (t : ℕ) :
    (losses F K E t).card ≤ 2^K.length + 2^((K.filter (· < t)).length + E.length) := by
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (deck_card _ _) (by simpa using deck_card F (K.filter (· < t) ++ E))

theorem match_suffix {a c r s : List ℕ} (h : SamePattern (a ++ r) (c ++ s))
    (e : a.length = c.length) : SamePattern r s := by
  rw [get_iff] at h ⊢
  have el := h.1
  simp only [List.length_append] at el
  refine ⟨by omega,?_⟩
  intro i j hi hj
  have w := h.2 (a.length+i) (a.length+j) (by rw [List.length_append]; omega)
    (by rw [List.length_append]; omega)
  rw [List.getD_append_right a r _ _ (by omega),List.getD_append_right a r _ _ (by omega),
      List.getD_append_right c s _ _ (by omega),List.getD_append_right c s _ _ (by omega),
      show a.length+i-a.length=i by omega,show a.length+j-a.length=j by omega,
      show a.length+i-c.length=i by omega,show a.length+j-c.length=j by omega] at w
  exact w

variable {α β : Type} {G : Finset α} {a c : α → List ℕ} {J : α → Finset β}
  {v : α → β → List ℕ} {m : ℕ}

theorem variants_injective (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    (decode : Set.InjOn (fun i => (F (a i), F (c i))) (G : Set α))
    (peak : ∀ i ∈ G, ∀ j ∈ J i, ∀ x ∈ a i ++ v i j, x < m)
    (copy : ∀ i ∈ G, ∀ j ∈ J i, SamePattern (v i j) (c i))
    (localinj : ∀ i ∈ G, Set.InjOn (fun j => F (a i ++ m :: v i j)) (J i : Set β)) :
    Set.InjOn (fun z => F (a z.1 ++ m :: v z.1 z.2)) (G.sigma J : Set (Σ _ : α, β)) := by
  rintro ⟨i,u⟩ hi ⟨k,w⟩ hk eq
  obtain ⟨gi,ju⟩ := mem_sigma.mp hi
  obtain ⟨gk,jw⟩ := mem_sigma.mp hk
  change F (a i ++ m :: v i u) = F (a k ++ m :: v k w) at eq
  obtain ⟨er,len⟩ := OMA.R_oeis_a371823_R2_H2_R2.peak_erase
    (peak i gi u ju) (peak k gk w jw) ((hf _ _).mp eq)
  have b : F (a i) = F (a k) := (hf _ _).mpr (match_prefix er len.symm)
  have r : F (c i) = F (c k) := by
    rw [← (hf _ _).mpr (copy i gi u ju),← (hf _ _).mpr (copy k gk w jw)]
    exact (hf _ _).mpr (match_suffix er len)
  have d : i = k := decode gi gk (Prod.ext b r)
  subst k
  have e : u = w := localinj i gi ju jw eq
  rw [e]

/-- A single bad prefix costs at most every mask in the right external
block, even when one such mask allows many different thresholds. -/
theorem surviving (F : List ℕ → List ℕ) (K E C : List ℕ) (t : ℕ)
    (decode : Set.InjOn (fun i => (F (a i), F (c i))) (G : Set α))
    (right : ∀ i ∈ G, (c i).Sublist C) :
    G.card - (2^K.length + 2^((K.filter (· < t)).length + E.length)) * 2^C.length ≤
      (G.filter fun i => F (a i) ∉ losses F K E t).card := by
  have bound : (G.filter fun i => F (a i) ∈ losses F K E t).card ≤
      (losses F K E t ×ˢ deck F C).card := by
    apply card_le_card_of_injOn (fun i => (F (a i),F (c i)))
    · intro i hi
      obtain ⟨h,e⟩ := mem_filter.mp hi
      exact mem_product.mpr ⟨e,mem_image.mpr
        ⟨_,List.mem_toFinset.mpr (List.mem_sublists.mpr (right i h)),rfl⟩⟩
    · intro i hi k hk eq
      exact decode (mem_filter.mp hi).1 (mem_filter.mp hk).1 eq
  rw [card_product] at bound
  have u := bound.trans (Nat.mul_le_mul (loss_card _ _ _ _) (deck_card _ _))
  have v := card_filter_add_card_filter_not (s:=G) (fun i => F (a i) ∈ losses F K E t)
  omega

theorem overlap_lower {C : List ℕ} {N : ℕ} {Y Z : Finset (List ℕ)}
    (hf : ∀ x y, F x = F y ↔ SamePattern x y) (low : ∀ x ∈ E, x < t)
    (decode : Set.InjOn (fun i => (F (a i), F (c i))) (G : Set α))
    (right : ∀ i ∈ G, (c i).Sublist C)
    (quota : ∀ i ∈ G, N ≤ (J i).card)
    (peak : ∀ i ∈ G, ∀ j ∈ J i, ∀ x ∈ a i ++ v i j, x < m)
    (copy : ∀ i ∈ G, ∀ j ∈ J i, SamePattern (v i j) (c i))
    (localinj : ∀ i ∈ G, Set.InjOn (fun j => F (a i ++ m :: v i j)) (J i : Set β))
    (both : ∀ i ∈ G, ∀ j ∈ J i, F (a i ++ m :: v i j) ∈ Y ∩ Z) :
    (G.card - (2^K.length + 2^((K.filter (· < t)).length + E.length)) * 2^C.length) * N ≤
      ((Y ∩ Z) \ deck F (K ++ E)).card := by
  let H := G.filter fun i => F (a i) ∉ losses F K E t
  have val : H.card*N ≤ (H.sigma J).card := by
    rw [card_sigma]
    exact le_trans (le_of_eq (show H.card * N = ∑ _ ∈ H, N by
      rw [sum_const,nsmul_eq_mul,Nat.cast_id]))
      (sum_le_sum fun i hi => quota i (mem_filter.mp hi).1)
  apply ((Nat.mul_le_mul_right _ (surviving F K E C t decode right)).trans val).trans
  apply card_le_card_of_injOn (fun z => F (a z.1 ++ m :: v z.1 z.2))
  · rintro ⟨i,j⟩ h
    obtain ⟨u,k⟩ := mem_sigma.mp h
    obtain ⟨gi,clean⟩ := mem_filter.mp u
    exact mem_sdiff.mpr ⟨both i gi j k,fun hit =>
      clean (swallowed hf low (peak i gi j k) hit)⟩
  · intro x hx y hy e
    have inc (z) (hz : z ∈ H.sigma J) : z ∈ G.sigma J :=
      mem_sigma.mpr ⟨(mem_filter.mp (mem_sigma.mp hz).1).1,(mem_sigma.mp hz).2⟩
    exact variants_injective hf decode peak copy localinj (inc x hx) (inc y hy) e

/-- Pure numerical consequence for |K| at least L+|E|. The hypothesized
mass of good exterior masks is 2^(-p) and each mask carries N variations. -/
theorem quantitative (G N p q U B O S : ℕ) (k c e ℓ : ℕ)
    (hk : ℓ+e ≤ k) (hu : p+2 ≤ U) (hb : B = 2^(k+U+c))
    (mass : B ≤ 2^p * G) (quota : q^p ≤ 8^p * N)
    (h : (G - (2^k + 2^(ℓ+e))*2^c) * N ≤ O)
    (small : S ≤ B) :
    q^p * B ≤ 16^p * (2*O) ∧ q^p * (2*B+S) ≤ 3 * 16^p * (2*O) := by
  let W := (2^k + 2^(ℓ+e))*2^c
  have w : (2*2^p)*W ≤ B := by
    have le : 2^k + 2^(ℓ+e) ≤ 2*2^k := by
      rw [two_mul]
      exact Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hk) _
    calc
      _ ≤ (2*2^p)*(2*2^k*2^c) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ le)
      _ = 2^(k+(p+2)+c) := by simp only [pow_add]; ring
      _ ≤ _ := by rw [hb]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have rem : B ≤ (2*2^p)*(G-W) := by
    have t := Nat.mul_le_mul_left (2*2^p) (show G ≤ (G-W)+W by omega)
    linarith only [t,w,mass]
  have gain : q^p * B ≤ 16^p * (2*O) := by
    calc
      _ ≤ (8^p*N)*((2*2^p)*(G-W)) := Nat.mul_le_mul quota rem
      _ = 16^p*(2*((G-W)*N)) := by rw [show 16 = (8:ℕ)*2 by rfl,mul_pow]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
  refine ⟨gain,?_⟩
  have s := Nat.mul_le_mul_left (q^p) small
  linarith only [s,gain]

theorem strict_gain {p q B O S : ℕ} (hq : 64 ≤ q) (hp : 0 < p) (hb : 0 < B)
    (gain : q^p * (2*B+S) ≤ 3 * 16^p * (2*O)) : 2*B+S < 2*O := by
  have w : 3 * 16^p < q^p := by
    calc
      _ < 4^p * 16^p := Nat.mul_lt_mul_of_pos_right
        (Nat.lt_of_succ_le (Nat.pow_le_pow_right (show 0 < (4:ℕ) by decide) (show 1 ≤ p by omega))) (Nat.pow_pos (show 0 < (16:ℕ) by decide))
      _ = 64^p := by rw [← mul_pow]; rfl
      _ ≤ _ := Nat.pow_le_pow_left hq _
  by_contra! bad
  have h := Nat.mul_lt_mul_of_pos_right w (show 0 < 2*B+S by omega)
  exact h.not_ge (gain.trans (Nat.mul_le_mul_left _ bad))

end LostPrefix

-- Combine the surplus and prefix estimates for an arbitrary old word.
open OMA.S_oeis_a371823 (SamePattern)
open MarkedSurplus (Board)
open Finset
open scoped Classical
namespace BoardOverlap

/-- The old board uses A m V Q C and the short word K E.
The surviving threshold of each external mask is encoded by J.
Only within-mask distinctness needs to be proved by the grid argument. -/
theorem criterion {α β : Type} (b : Board) (hd : 0 < b.D)
    {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {K E : List ℕ} {t : ℕ} (low : ∀ x ∈ E, x < t)
    (split : b.A ++ (b.J ++ b.C) = K ++ E)
    (long : (K.filter (· < t)).length + E.length ≤ K.length)
    {p q N U : ℕ} (size : b.A.length = K.length+U)
    (pu : p+2 ≤ U) (hp : 0 < p) (hq : 64 ≤ q)
    {G : Finset α} {a c : α → List ℕ} {J : α → Finset β} {v : α → β → List ℕ}
    (mass : b.B ≤ 2^p * G.card)
    (quota : q^p ≤ 8^p * N) (many : ∀ i ∈ G, N ≤ (J i).card)
    (decode : Set.InjOn (fun i => (F (a i), F (c i))) (G : Set α))
    (right : ∀ i ∈ G, (c i).Sublist b.C)
    (peak : ∀ i ∈ G, ∀ j ∈ J i, ∀ x ∈ a i ++ v i j, x < b.m)
    (copy : ∀ i ∈ G, ∀ j ∈ J i, SamePattern (v i j) (c i))
    (distinct : ∀ i ∈ G, Set.InjOn (fun j => F (a i ++ b.m :: v i j)) (J i : Set β))
    (both : ∀ i ∈ G, ∀ j ∈ J i, F (a i ++ b.m :: v i j) ∈
      b.Y F ∩ LostPrefix.deck F ((b.A ++ b.J) ++ (b.m+1)::b.C)) :
    let m := b.m
    let a := b.old
    let c := b.C
    let l := a.filter (· < m)
    let r := c.filter (· < m)
    let X := (l++r).sublists.toFinset.image F
    let Y := (a++c).sublists.toFinset.image F
    let Z := (l++(m+1)::r).sublists.toFinset.image F
    let S := a.sublists.toFinset ×ˢ c.sublists.toFinset
    let W := (S.filter fun p => F (p.1++p.2) ∉ X).image fun p => (F (p.1++p.2), p.1.length)
    let B := 2 ^ ((l++r).length - Nat.dist l.length ((a++c).idxOf m))
    q^p * (2*B + (W.card - (Y \ X).card)) ≤
      3 * 16^p * (2*((Y ∩ Z) \ X).card) ∧
    2 * X.card + 2 * B + W.card < 2 * (Y ∩ Z).card + (Y \ X).card := by
  let New := LostPrefix.deck F ((b.A ++ b.J) ++ (b.m+1)::b.C)
  let D := (b.Y F ∩ New) \ b.X F
  have dx : b.X F = LostPrefix.deck F (K ++ E) := by rw [← split]; rfl
  have occ : (G.card - (2^K.length + 2^((K.filter (· < t)).length + E.length))
      * 2^b.C.length)*N ≤ D.card := by
    unfold D
    rw [dx]
    exact LostPrefix.overlap_lower hf low decode right many peak copy distinct both
  have hb : b.B = 2^(K.length+U+b.C.length) := by unfold Board.B; rw [size]
  have small : (b.W F).card - (b.Y F \ b.X F).card ≤ b.B := by
    have h : 2 ≤ (2:ℕ)^(2*b.D) :=
      Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 1 ≤ 2*b.D by omega)
    exact Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right _ h).trans (MarkedSurplus.short_bound b hd hf)) (by decide)
  have qs := (LostPrefix.quantitative _ _ _ _ _ _ _ _ _ _ _ _
    long pu hb mass quota occ small).2
  have strict := LostPrefix.strict_gain hq hp
    (show 0 < b.B by unfold Board.B; exact Nat.pow_pos (by decide)) qs
  have total : D.card + (b.X F).card = (b.Y F ∩ New).card :=
    card_sdiff_add_card_eq_card (MarkedSurplus.base_subset b F)
  have failure : 2 * (b.X F).card + 2*b.B + (b.W F).card <
      2 * (b.Y F ∩ New).card + (b.Y F \ b.X F).card := by omega
  obtain ⟨cut,tail,idx⟩ := MarkedSurplus.old_cut b
  have base : (b.A ++ b.J ++ b.C).length -
      Nat.dist (b.A ++ b.J).length b.A.length = b.A.length + b.C.length := by
    simp only [List.length_append,Nat.dist]
    omega
  dsimp only
  rw [cut,tail,idx,base,List.append_assoc b.A b.J b.C]
  exact ⟨qs,failure⟩

end BoardOverlap

#print axioms MarkedSurplus.peak
#print axioms MarkedSurplus.get_mem
#print axioms MarkedSurplus.last_T
#print axioms MarkedSurplus.at_V
#print axioms MarkedSurplus.at_Q
#print axioms MarkedSurplus.at_C
#print axioms MarkedSurplus.q_positions
#print axioms MarkedSurplus.below_size
#print axioms MarkedSurplus.low_v
#print axioms MarkedSurplus.high_c
#print axioms MarkedSurplus.shared
#print axioms MarkedSurplus.mark_le
#print axioms MarkedSurplus.mark_unique
#print axioms MarkedSurplus.card_sub
#print axioms MarkedSurplus.card_box
#print axioms MarkedSurplus.mem_box
#print axioms MarkedSurplus.good_count
#print axioms MarkedSurplus.split_occ
#print axioms MarkedSurplus.cover
#print axioms MarkedSurplus.surplus_le
#print axioms MarkedSurplus.recover
#print axioms MarkedSurplus.tilted
#print axioms MarkedSurplus.sliced
#print axioms MarkedSurplus.upper_bound
#print axioms MarkedSurplus.lower_bound
#print axioms MarkedSurplus.total_error
#print axioms MarkedSurplus.bound
#print axioms MarkedSurplus.short_bound
#print axioms MarkedSurplus.old_cut
#print axioms MarkedSurplus.base_subset
#print axioms MarkedSurplus.all_marked
#print axioms MarkedSurplus.platform_bound
#print axioms MarkedSurplus.platform_failure
#print axioms LostPrefix.deck_card
#print axioms LostPrefix.match_prefix
#print axioms LostPrefix.split_prefix
#print axioms LostPrefix.swallowed
#print axioms LostPrefix.loss_card
#print axioms LostPrefix.match_suffix
#print axioms LostPrefix.variants_injective
#print axioms LostPrefix.surviving
#print axioms LostPrefix.overlap_lower
#print axioms LostPrefix.quantitative
#print axioms LostPrefix.strict_gain
#print axioms BoardOverlap.criterion
