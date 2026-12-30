-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 snowmanonice
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Dist
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

-- A maximal packing supplies a small set of exceptional points.

open Finset
open scoped Classical
namespace ExchangeZones
variable {n L : ℕ}
abbrev Pair (n : ℕ) := Fin n × Fin n
def strip (f : Fin n → Fin n) (a b : Fin n) :=
  univ.filter fun i => min (f a).val (f b).val ≤ (f i).val ∧
    (f i).val ≤ max (f a).val (f b).val
def zone (y : Fin n → Fin n) (p : Pair n) := strip id p.1 p.2 ∪ strip y p.1 p.2
def near (y : Fin n → Fin n) (L : ℕ) (p : Pair n) :=
  p.1 ≠ p.2 ∧ Nat.dist p.1.val p.2.val < L ∧ Nat.dist (y p.1).val (y p.2).val < L
def pad (f : Fin n → Fin n) (L : ℕ) (z : Fin n) :=
  univ.filter fun i => Nat.dist (f i).val (f z).val < L
def shell (y : Fin n → Fin n) (L : ℕ) (p : Pair n) :=
  (zone y p).biUnion fun z => pad id L z ∪ pad y L z

theorem strip_count (f : Fin n → Fin n) (inj : Function.Injective f) (a b : Fin n)
    (h : Nat.dist (f a).val (f b).val < L) : (strip f a b).card ≤ L := by
  apply le_trans (b := (Icc (min (f a).val (f b).val) (max (f a).val (f b).val)).card)
  · exact card_le_card_of_injOn (fun i => (f i).val)
      (fun i hi => mem_Icc.mpr (mem_filter.mp hi).2)
      (fun _ _ _ _ e => inj (Fin.ext e))
  · rw [Nat.card_Icc]
    unfold Nat.dist at h
    omega

theorem pad_count (f : Fin n → Fin n) (inj : Function.Injective f) (z : Fin n) :
    (pad f L z).card ≤ 2*L := by
  apply le_trans (b := (Ico ((f z).val - L) ((f z).val + L)).card)
  · refine card_le_card_of_injOn (fun i => (f i).val) ?_ (fun _ _ _ _ e => inj (Fin.ext e))
    intro i hi
    have h := (mem_filter.mp hi).2
    unfold Nat.dist at h
    exact mem_Ico.mpr (by dsimp; omega)
  · rw [Nat.card_Ico]
    omega

theorem zone_count {y : Fin n → Fin n} (inj : Function.Injective y)
    {p : Pair n} (h : near y L p) : (zone y p).card ≤ 2*L := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add
    (strip_count id Function.injective_id _ _ h.2.1) (strip_count y inj _ _ h.2.2))

theorem shell_count {y : Fin n → Fin n} (inj : Function.Injective y)
    {p : Pair n} (h : near y L p) : (shell y L p).card ≤ 8*L*L := by
  have cap (z : Fin n) : (pad id L z ∪ pad y L z).card ≤ 4*L := by
    have k := (card_union_le _ _).trans (Nat.add_le_add
      (pad_count (L:=L) id Function.injective_id z) (pad_count (L:=L) y inj z))
    omega
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun z _ => cap z)).trans
  rw [sum_const,nsmul_eq_mul,Nat.cast_id]
  exact (Nat.mul_le_mul_right _ (zone_count inj h)).trans (by exact le_of_eq (by ring))

theorem shielded (y : Fin n → Fin n) {i j : Fin n} {p : Pair n}
    (h : near y L (i,j)) (ov : ¬Disjoint (zone y (i,j)) (zone y p)) :
    i ∈ shell y L p := by
  obtain ⟨z,u,v⟩ := not_disjoint_iff.mp ov
  refine mem_biUnion.mpr ⟨z,v,?_⟩
  have g (f : Fin n → Fin n) (c : Nat.dist (f i).val (f j).val < L)
      (hz : z ∈ strip f i j) : i ∈ pad f L z := by
    have k := (mem_filter.mp hz).2
    unfold Nat.dist at c
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold Nat.dist
    omega
  rcases mem_union.mp u with r|r
  · exact mem_union_left _ (g id h.2.1 r)
  · exact mem_union_right _ (g y h.2.2 r)

theorem packing (y : Fin n → Fin n) (inj : Function.Injective y) (L : ℕ) :
    ∃ (I : Finset (Pair n)) (E : Finset (Fin n)),
      (∀ p ∈ I, near y L p) ∧
      (∀ p ∈ I, ∀ q ∈ I, p ≠ q → Disjoint (zone y p) (zone y q)) ∧
      E.card ≤ I.card*(8*L*L) ∧
      ∀ i j, Nat.dist i.val j.val < L → Nat.dist (y i).val (y j).val < L →
        i ≠ j → i ∈ E := by
  let good (I : Finset (Pair n)) :=
    (∀ p ∈ I, near y L p) ∧
    ∀ p ∈ I, ∀ q ∈ I, p ≠ q → Disjoint (zone y p) (zone y q)
  let H := (univ : Finset (Pair n)).powerset.filter good
  have ex : H.Nonempty := ⟨∅,by simp [H,good]⟩
  obtain ⟨I,hI,best⟩ := exists_max_image H card ex
  obtain ⟨ne,sep⟩ := (mem_filter.mp hI).2
  refine ⟨I,I.biUnion (shell y L),ne,sep,?_,?_⟩
  · apply card_biUnion_le.trans
    apply (sum_le_sum (fun p hp => shell_count inj (ne p hp))).trans
    simp
  · intro i j u v neq
    have e : near y L (i,j) := ⟨neq,u,v⟩
    by_cases h : ∃ p ∈ I, ¬Disjoint (zone y (i,j)) (zone y p)
    · obtain ⟨p,hp,w⟩ := h
      exact mem_biUnion.mpr ⟨p,hp,shielded y e w⟩
    push Not at h
    have fresh : (i,j) ∉ I := by
      intro y0
      have hi : i ∈ zone y (i,j) := mem_union_left _ (by simp [strip])
      exact disjoint_left.mp (h _ y0) hi hi
    have add : insert (i,j) I ∈ H := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_,?_⟩
      · intro p hp
        rcases mem_insert.mp hp with rfl|g
        · exact e
        · exact ne _ g
      · intro p hp q hq d
        rcases mem_insert.mp hp with rfl|gp <;> rcases mem_insert.mp hq with rfl|gq
        · exact (d rfl).elim
        · exact h _ gq
        · exact (h _ gp).symm
        · exact sep _ gp _ gq d
    have bad := best _ add
    rw [card_insert_of_notMem fresh] at bad
    omega

end ExchangeZones

#print axioms ExchangeZones.strip_count
#print axioms ExchangeZones.pad_count
#print axioms ExchangeZones.zone_count
#print axioms ExchangeZones.shell_count
#print axioms ExchangeZones.shielded
#print axioms ExchangeZones.packing
