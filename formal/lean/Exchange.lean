-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 snowmanonice
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Tauto

-- Counting masks after a collection of disjoint local replacements.
namespace PatternExchange

open Finset
open scoped Classical

variable {α ι β : Type} [DecidableEq α] [DecidableEq ι] [DecidableEq β]

def allowed (U : Finset α) (A bad : ι → Finset α) (I : Finset ι) :=
  U.powerset.filter fun X => ∀ i ∈ I, X ∩ A i ≠ bad i

def overwrite (B X Y : Finset α) : Finset α := (X \ B) ∪ Y

theorem on_block {B X Y : Finset α} (sub : Y ⊆ B) :
    overwrite B X Y ∩ B = Y := by
  ext z
  simp only [overwrite,mem_inter,mem_union,mem_sdiff]
  by_cases h : z ∈ Y
  · exact iff_of_true ⟨Or.inr h,sub h⟩ h
  · tauto

theorem off_block {B X Y C : Finset α} (sub : Y ⊆ B) (sep : Disjoint B C) :
    overwrite B X Y ∩ C = X ∩ C := by
  ext z
  simp only [overwrite,mem_inter,mem_union,mem_sdiff]
  have k : z ∈ C → z ∉ B := fun hz hb => disjoint_left.mp sep hb hz
  have h : z ∈ Y → z ∈ B := fun hy => sub hy
  tauto

theorem restore (B X : Finset α) {Y : Finset α} (sub : Y ⊆ B) :
    overwrite B (overwrite B X Y) (X ∩ B) = X := by
  ext z
  simp only [overwrite,mem_inter,mem_union,mem_sdiff]
  have h : z ∈ Y → z ∈ B := fun hy => sub hy
  tauto

omit [DecidableEq ι] in
theorem still_allowed {U : Finset α} {A bad : ι → Finset α} {I : Finset ι}
    {i : ι} {X Y : Finset α}
    (inside : A i ⊆ U) (sep : ∀ j ∈ I, Disjoint (A i) (A j))
    (hx : X ∈ allowed U A bad I) (sub : Y ⊆ A i) :
    overwrite (A i) X Y ∈ allowed U A bad I := by
  obtain ⟨u,f⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset
    (sdiff_subset.trans (mem_powerset.mp u)) (sub.trans inside)),?_⟩
  intro j hj
  rw [off_block sub (sep j hj)]
  exact f j hj

/-- A witness for every image value can simultaneously avoid all bad states.
Only the single local replacement law below has to be checked in an application. -/
theorem normalize {U : Finset α} {A bad : ι → Finset α} {I : Finset ι}
    {g : Finset α → β}
    (inside : ∀ i ∈ I, A i ⊆ U) (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
    (sw : ∀ i ∈ I, ∀ X ⊆ U, X ∩ A i = bad i →
       ∃ Y ⊆ A i, Y ≠ bad i ∧ g (overwrite (A i) X Y) = g X) :
    U.powerset.image g ⊆ (allowed U A bad I).image g := by
  induction I using Finset.induction_on with
  | empty => simp [allowed]
  | @insert i I hi ih =>
    have a := mem_insert_self i I
    have b := fun j (hj : j ∈ I) => (show j ∈ insert i I from mem_insert_of_mem hj)
    have d : ∀ j ∈ I, Disjoint (A i) (A j) :=
      fun j hj => sep i a j (b j hj) (by rintro rfl; exact hi hj)
    have h := ih (fun j hj => inside j (b j hj))
      (fun j hj k hk => sep j (b j hj) k (b k hk))
      (fun j hj => sw j (b j hj))
    intro t ht
    obtain ⟨X,hX,rfl⟩ := mem_image.mp (h ht)
    obtain ⟨u,f⟩ := mem_filter.mp hX
    by_cases eq : X ∩ A i = bad i
    · obtain ⟨Y,sub,ne,same⟩ := sw i a X (mem_powerset.mp u) eq
      have r := mem_filter.mp (still_allowed (inside i a) d hX sub)
      refine mem_image.mpr ⟨_,mem_filter.mpr ⟨r.1,?_⟩,same⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|m
      · rwa [on_block sub]
      · exact r.2 j m
    · refine mem_image.mpr ⟨X,mem_filter.mpr ⟨u,?_⟩,rfl⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|m
      · exact eq
      · exact f j m

/-- Replace the block of a new admissible mask by arbitrary data and save its old state.
The resulting encoding gives the sharp factor (2^|A_i| - 1)/2^|A_i|. -/
theorem one_step {U : Finset α} {A bad : ι → Finset α} {I : Finset ι}
    {i : ι} (inside : A i ⊆ U) (sep : ∀ j ∈ I, Disjoint (A i) (A j))
    (hb : bad i ⊆ A i) :
    (allowed U A bad (insert i I)).card * 2^(A i).card ≤
    (allowed U A bad I).card * (2^(A i).card - 1) := by
  let f (p : Finset α × Finset α) := (overwrite (A i) p.1 p.2,p.1 ∩ A i)
  let left := allowed U A bad (insert i I) ×ˢ (A i).powerset
  let right := allowed U A bad I ×ˢ (A i).powerset.erase (bad i)
  have h : left.card ≤ right.card := by
    refine card_le_card_of_injOn f ?_ ?_
    · rintro ⟨X,Y⟩ hp
      obtain ⟨hx,hy⟩ := mem_product.mp hp
      obtain ⟨u,b⟩ := mem_filter.mp hx
      have good : X ∈ allowed U A bad I :=
        mem_filter.mpr ⟨u,fun j hj => b j (mem_insert_of_mem hj)⟩
      exact mem_product.mpr ⟨still_allowed inside sep good (mem_powerset.mp hy),
        mem_erase.mpr ⟨b i (mem_insert_self _ _),mem_powerset.mpr inter_subset_right⟩⟩
    · have inv (p) (hp : p ∈ left) : f (f p) = p := by
        have h := mem_powerset.mp (mem_product.mp hp).2
        exact Prod.ext (restore _ _ h) (on_block h)
      intro x hx y hy he
      exact (inv x hx).symm.trans ((congrArg f he).trans (inv y hy))
  simpa only [left,right,card_product,card_erase_of_mem (mem_powerset.mpr hb),card_powerset] using h

theorem disjoint_product {U : Finset α} {A bad : ι → Finset α} {I : Finset ι}
    {g : Finset α → β}
    (inside : ∀ i ∈ I, A i ⊆ U) (sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j))
    (hb : ∀ i ∈ I, bad i ⊆ A i)
    (sw : ∀ i ∈ I, ∀ X ⊆ U, X ∩ A i = bad i →
       ∃ Y ⊆ A i, Y ≠ bad i ∧ g (overwrite (A i) X Y) = g X) :
    (U.powerset.image g).card * (∏ i ∈ I, 2^(A i).card) ≤
      2^U.card * (∏ i ∈ I, (2^(A i).card - 1)) := by
  refine (Nat.mul_le_mul_right _ ((card_le_card (normalize inside sep sw)).trans card_image_le)).trans ?_
  clear sw
  induction I using Finset.induction_on with
  | empty => simp [allowed]
  | @insert i I hi ih =>
    have a := mem_insert_self i I
    have b := fun j (hj : j ∈ I) => (show j ∈ insert i I from mem_insert_of_mem hj)
    have d : ∀ j ∈ I, Disjoint (A i) (A j) :=
      fun j hj => sep i a j (b j hj) (by rintro rfl; exact hi hj)
    have v := one_step (bad := bad) (inside i a) d (hb i a)
    have h := ih (fun j hj => inside j (b j hj))
      (fun j hj k hk => sep j (b j hj) k (b k hk)) (fun j hj => hb j (b j hj))
    rw [prod_insert hi,prod_insert hi,← mul_assoc]
    apply (Nat.mul_le_mul_right _ v).trans
    rw [mul_right_comm,mul_comm (2^(A i).card-1),← mul_assoc]
    exact Nat.mul_le_mul_right _ h

end PatternExchange

#print axioms PatternExchange.on_block
#print axioms PatternExchange.off_block
#print axioms PatternExchange.restore
#print axioms PatternExchange.still_allowed
#print axioms PatternExchange.normalize
#print axioms PatternExchange.one_step
#print axioms PatternExchange.disjoint_product
