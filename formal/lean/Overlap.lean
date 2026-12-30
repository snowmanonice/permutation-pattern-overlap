-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 snowmanonice
import OMAReductions.R_oeis_a371823_R2_H2_R2

-- Overlap upper bounds. Parent definitions and peak_erase from @qtyan0721, PR #390177.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/390177
-- The two-witness argument uses the same new-pattern condition as #405918.

open OMA.S_oeis_a371823 OMA.R_oeis_a371823_R2_H2_R2 Finset
open scoped Classical
namespace OverlapMultiplicity

abbrev masks (v : List ℕ) := v.sublists.toFinset
abbrev deck (F : List ℕ → List ℕ) (v : List ℕ) := (masks v).image F
abbrev fibre (F : List ℕ → List ℕ) (v u : List ℕ) :=
  (masks v).filter fun w => F w = F u
abbrev peak (F : List ℕ → List ℕ) (m : ℕ) (u v : List ℕ) := F (u++m::v)

theorem fresh {F : List ℕ → List ℕ} {A B t : List ℕ} {m : ℕ}
    (hy : t ∈ deck F (A++m::B)) (hx : t ∉ deck F (A++B)) :
    ∃ u ∈ masks A, ∃ v ∈ masks B, peak F m u v = t := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  obtain ⟨u,w,rfl,hu,hw⟩ := List.sublist_append_iff.mp
    (List.mem_sublists.mp (List.mem_toFinset.mp hz))
  rcases List.sublist_cons_iff.mp hw with hb|⟨v,rfl,hv⟩
  · exact (hx (mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.mem_sublists.mpr
      (hu.append hb)),rfl⟩)).elim
  · exact ⟨u,List.mem_toFinset.mpr (List.mem_sublists.mpr hu),v,
      List.mem_toFinset.mpr (List.mem_sublists.mpr hv),rfl⟩

theorem both_sides {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    {x y u v : List ℕ} {m m' : ℕ}
    (lo : ∀ z ∈ x++y, z < m) (hi : ∀ z ∈ u++v, z < m')
    (same : peak F m x y = peak F m' u v) : F x = F u ∧ F y = F v := by
  obtain ⟨h,e⟩ := peak_erase lo hi ((hf _ _).mp same)
  obtain ⟨l,c⟩ := get_iff.mp h
  rw [List.length_append,List.length_append] at l
  rw [hf,hf,get_iff,get_iff]
  constructor
  · refine ⟨e,?_⟩
    intro i j a b
    have g := c i j (by simp; omega) (by simp; omega)
    rwa [List.getD_append _ _ _ _ a,List.getD_append _ _ _ _ b,
      List.getD_append _ _ _ _ (show i < u.length by omega),
      List.getD_append _ _ _ _ (show j < u.length by omega)] at g
  · refine ⟨by omega,?_⟩
    intro i j a b
    have g := c (x.length+i) (x.length+j) (by simp; omega) (by simp; omega)
    rw [List.getD_append_right x y _ _ (show x.length ≤ x.length+i by omega),
      List.getD_append_right x y _ _ (show x.length ≤ x.length+j by omega),
      List.getD_append_right u v _ _ (show u.length ≤ x.length+i by omega),
      List.getD_append_right u v _ _ (show u.length ≤ x.length+j by omega),
      ← e, Nat.add_sub_cancel_left,Nat.add_sub_cancel_left] at g
    exact g

/-- An average of minima. Only the two exterior sublists are summed over.
For fixed x,v, the old witness y and the new witness u need not be related
to one another; either one by itself determines the common pattern. -/
theorem exterior_sum {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    (A J C : List ℕ) {m m' : ℕ} (lo : ∀ z ∈ A++J++C, z < m)
    (hi : ∀ z ∈ A++J++C, z < m') :
    ((deck F (A++m::(J++C)) ∩ deck F ((A++J)++m'::C)) \ deck F (A++J++C)).card ≤
      ∑ x ∈ masks A, ∑ v ∈ masks C,
        min (fibre F (A++J) x).card (fibre F (J++C) v).card := by
  let T (x v : List ℕ) :=
    ((fibre F (A++J) x).image fun u => peak F m' u v) ∩
    ((fibre F (J++C) v).image fun y => peak F m x y)
  have bound (x v) :
      (T x v).card ≤ min (fibre F (A++J) x).card (fibre F (J++C) v).card :=
    le_min ((card_le_card inter_subset_left).trans card_image_le)
           ((card_le_card inter_subset_right).trans card_image_le)
  apply le_trans (b := ((masks A).biUnion fun x => (masks C).biUnion (T x)).card)
  · refine card_le_card ?_
    intro t ht
    obtain ⟨hy,nx⟩ := mem_sdiff.mp ht
    obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
    obtain ⟨u,hu,v,hv,ev⟩ := fresh h₂ nx
    rw [List.append_assoc] at nx lo
    obtain ⟨x,hx,y,hy,ey⟩ := fresh h₁ nx
    have low {a b c d : List ℕ} {M : ℕ} (ha : a ∈ masks c) (hb : b ∈ masks d)
        (h : ∀ z ∈ c++d, z < M) : ∀ z ∈ a++b, z < M := fun z hz =>
      h z (((List.mem_sublists.mp (List.mem_toFinset.mp ha)).append
        (List.mem_sublists.mp (List.mem_toFinset.mp hb))).subset hz)
    have eq := both_sides hf (low hx hy lo) (low hu hv hi) (ey.trans ev.symm)
    exact mem_biUnion.mpr ⟨x,hx,mem_biUnion.mpr ⟨v,hv,mem_inter.mpr
      ⟨mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,eq.1.symm⟩,ev⟩,
       mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,eq.2⟩,ey⟩⟩⟩⟩
  · exact card_biUnion_le.trans (sum_le_sum fun x _ =>
      card_biUnion_le.trans (sum_le_sum fun v _ => bound x v))

theorem exterior_uniform {F : List ℕ → List ℕ} (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    (A J C : List ℕ) {m m' : ℕ} (lo : ∀ z ∈ A++J++C, z < m)
    (hi : ∀ z ∈ A++J++C, z < m')
    (D : ℕ) (limit : ∀ z, (fibre F (A++J++C) z).card ≤ D) :
    ((deck F (A++m::(J++C)) ∩ deck F ((A++J)++m'::C)) \ deck F (A++J++C)).card ≤
      2^(A.length + C.length) * D := by
  have count (s : List ℕ) : (masks s).card ≤ 2^s.length := by
    simpa [masks] using List.toFinset_card_le s.sublists
  have up (x : List ℕ) : (fibre F (A++J) x).card ≤ D := by
    apply (card_le_card ?_).trans (limit x)
    intro w hw
    obtain ⟨u,h⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr
      ((List.mem_sublists.mp (List.mem_toFinset.mp u)).trans (List.sublist_append_left _ _))),h⟩
  apply (exterior_sum hf A J C lo hi).trans
  calc
    _ ≤ ∑ _ ∈ masks A, ∑ _ ∈ masks C, D :=
      sum_le_sum fun x _ => sum_le_sum fun _ _ => (min_le_left _ _).trans (up x)
    _ = (masks A).card * (masks C).card * D := by simp [mul_assoc]
    _ ≤ _ := by rw [pow_add]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (count _) (count _))

end OverlapMultiplicity

#print axioms OverlapMultiplicity.fresh
#print axioms OverlapMultiplicity.both_sides
#print axioms OverlapMultiplicity.exterior_sum
#print axioms OverlapMultiplicity.exterior_uniform
