-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 snowmanonice
import Mathlib.Combinatorics.SetFamily.HarrisKleitman
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
Finite counting estimates for dense pattern overlaps. This file treats
fair independent bits, including overlapping increasing events. The maps
from grid masks to actual words are a separate part of the paper proof.
-/
open Finset
open scoped Classical
namespace DenseMasks

section Harris
variable {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]

noncomputable def mass (A : Finset (Finset α)) : ℝ :=
  A.card / (2:ℝ)^(Fintype.card α)

theorem mass_mono (A B : Finset (Finset α))
    (a : IsUpperSet (A : Set (Finset α))) (b : IsUpperSet (B : Set (Finset α))) :
    mass A * mass B ≤ mass (A ∩ B) := by
  let d := (2:ℝ)^(Fintype.card α)
  have hd : 0 < d := by unfold d; positivity
  have h : (A.card:ℝ) * B.card ≤ d * (A ∩ B).card := by
    unfold d
    exact_mod_cast a.le_card_inter_finset b
  unfold mass
  change A.card / d * (B.card / d) ≤ (A ∩ B).card / d
  rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hd hd) hd]
  linarith only [mul_le_mul_of_nonneg_right h hd.le]

noncomputable def satisfy (events : ι → Finset (Finset α)) (s : Finset ι) :=
  univ.filter fun x => ∀ i ∈ s, x ∈ events i

theorem conjunction (events : ι → Finset (Finset α)) (s : Finset ι) (x : ℝ)
    (hx : 0 ≤ x)
    (good : ∀ i ∈ s, IsUpperSet (events i : Set (Finset α)))
    (often : ∀ i ∈ s, x ≤ mass (events i)) :
    x^s.card ≤ mass (satisfy events s) := by
  induction s using Finset.induction_on with
  | empty => simp [satisfy,mass,Fintype.card_finset]
  | @insert i s hi ih =>
    have inc : IsUpperSet (satisfy events s : Set (Finset α)) := by
      intro a b h ha
      apply mem_filter.mpr
      exact ⟨mem_univ _, fun j hj =>
        good j (mem_insert_of_mem hj) h ((mem_filter.mp ha).2 j hj)⟩
    have eq : satisfy events (insert i s) = events i ∩ satisfy events s := by
      ext m
      simp [satisfy]
    rw [eq,card_insert_of_notMem hi,pow_succ']
    have g := good i (mem_insert_self _ _)
    have h := often i (mem_insert_self _ _)
    have t := ih (fun j hj => good j (mem_insert_of_mem hj))
      (fun j hj => often j (mem_insert_of_mem hj))
    exact (mul_le_mul h t (pow_nonneg hx _) (hx.trans h)).trans (mass_mono _ _ g inc)

theorem block_loss (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (w z e : ℕ)
    (cap : e ≤ w*z) (small : (w:ℝ)*x ≤ 1/2) :
    (1/2:ℝ)^z ≤ (1-x)^e := by
  have hb : (1/2:ℝ) ≤ (1-x)^w := by
    have h := one_add_mul_le_pow (show -2 ≤ -x by linarith) w
    rw [← sub_eq_add_neg] at h
    linarith only [small,h]
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hb z
  rw [← pow_mul] at h
  exact h.trans (pow_le_pow_of_le_one (by linarith) (by linarith) cap)

/-- Two budgets for the same conjunction. In the intended application
m is the total number of letters, p the number of free grid rows, and
k controls the desired density. No independence between tests is used. -/
theorem dual_budget (events : ι → Finset (Finset α)) (s : Finset ι)
    {p m k w : ℕ} (cap : s.card ≤ 4*m) (size : m ≤ w*p) (kw : k ≤ w)
    (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) (small : 4*(w:ℝ)*x ≤ 1/2)
    (good : ∀ i ∈ s, IsUpperSet (events i : Set (Finset α)))
    (often : ∀ i ∈ s, 1-x ≤ mass (events i)) :
    (1/2:ℝ)^p ≤ mass (satisfy events s) ∧
    (1/2:ℝ)^m ≤ (mass (satisfy events s))^k := by
  have main := conjunction events s (1-x) (sub_nonneg.mpr hx') good often
  constructor
  · apply le_trans _ main
    apply block_loss x hx hx' (4*w)
    · rw [mul_assoc]
      exact cap.trans (Nat.mul_le_mul_left 4 size)
    · push_cast
      exact small
  · apply le_trans _ (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr hx') _) main k)
    rw [← pow_mul]
    apply block_loss x hx hx' (4*w)
    · calc
        _ ≤ (4*m)*w := Nat.mul_le_mul cap kw
        _ = _ := by ring
    · push_cast
      exact small

end Harris

section Row
variable {α ι : Type} [DecidableEq α] [DecidableEq ι]

def wt (P : ι → Finset α) (s : Finset ι) (x : Finset α) : ℕ :=
  ∏ i ∈ s, if P i ⊆ x then 1 else 2

omit [DecidableEq ι] in
theorem untouched (P : ι → Finset α) (s : Finset ι) (x : Finset α) (a : α)
    (h : ∀ i ∈ s, a ∉ P i) : wt P s (insert a x) = wt P s x := by
  unfold wt
  refine prod_congr rfl fun i hi => ?_
  have e : P i ⊆ insert a x ↔ P i ⊆ x := by
    refine ⟨fun g u hu => ?_, fun g => g.trans (subset_insert _ _)⟩
    exact (mem_insert.mp (g hu)).resolve_left (fun e => h i hi (e ▸ hu))
  simp only [e]

theorem wt_hits (P : ι → Finset α) (s : Finset ι) (x : Finset α) :
    wt P s x * 2^(s.filter fun i => P i ⊆ x).card = 2^s.card := by
  induction s using Finset.induction_on with
  | empty => simp [wt]
  | @insert i s hi ih =>
    rw [show wt P (insert i s) x = (if P i ⊆ x then 1 else 2) * wt P s x
      from prod_insert hi,card_insert_of_notMem hi,filter_insert]
    by_cases v : P i ⊆ x
    · rw [if_pos v, if_pos v, card_insert_of_notMem (by simp [hi]), pow_succ,
        one_mul, ← mul_assoc, ih, pow_succ]
    · rw [if_neg v, if_neg v, mul_assoc, ih,pow_succ']

/-- Exact exponential moment for disjoint pairs of cells in one row.
The four local choices have weights 2,2,2,1. -/
theorem weighted_pairs (P : ι → Finset α) (s : Finset ι) (A : Finset α)
    (two : ∀ i ∈ s, (P i).card = 2)
    (ind : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i) (P j))
    (sub : ∀ i ∈ s, P i ⊆ A) :
    4^s.card * (∑ x ∈ A.powerset, wt P s x) = 7^s.card * 2^A.card := by
  induction s using Finset.induction_on generalizing A with
  | empty => simp [wt]
  | @insert i s hi ih =>
    obtain ⟨a,b,ne,pi⟩ := card_eq_two.mp (two i (mem_insert_self _ _))
    have both := sub i (mem_insert_self _ _)
    rw [pi,insert_subset_iff,singleton_subset_iff] at both
    let B := (A.erase a).erase b
    have na : a ∉ B := by simp [B]
    have nb : b ∉ B := by simp [B]
    have re : A = insert a (insert b B) := by
      unfold B
      rw [insert_erase (mem_erase.mpr ⟨ne.symm,both.2⟩),insert_erase both.1]
    have av : a ∉ insert b B := by simp [ne,na]
    have sz : A.card = B.card + 1 + 1 := by
      calc
        _ = (insert a (insert b B)).card := congrArg Finset.card re
        _ = _ := by rw [card_insert_of_notMem av,card_insert_of_notMem nb]
    have miss (j) (hj : j ∈ s) : a ∉ P j ∧ b ∉ P j := by
      have d := ind i (mem_insert_self _ _) j (mem_insert_of_mem hj)
        (fun e => hi (e ▸ hj))
      rw [pi] at d
      exact ⟨disjoint_left.mp d (by simp),disjoint_left.mp d (by simp)⟩
    have inn : ∀ j ∈ s, P j ⊆ B := by
      intro j hj u hu
      obtain ⟨fa,fb⟩ := miss j hj
      exact mem_erase.mpr ⟨fun e => fb (e ▸ hu),mem_erase.mpr
        ⟨fun e => fa (e ▸ hu),sub j (mem_insert_of_mem hj) hu⟩⟩
    have old := ih B (fun j hj => two j (mem_insert_of_mem hj))
      (fun j hj k hk => ind j (mem_insert_of_mem hj) k (mem_insert_of_mem hk)) inn
    have total : (∑ x ∈ A.powerset, wt P (insert i s) x) = 7 * ∑ x ∈ B.powerset, wt P s x := by
      rw [re,sum_powerset_insert av,sum_powerset_insert nb,sum_powerset_insert nb,mul_sum,
        ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro x hx
      have ax : a ∉ x := fun h => na (mem_powerset.mp hx h)
      have bx : b ∉ x := fun h => nb (mem_powerset.mp hx h)
      have split (y) : wt P (insert i s) y =
          (if P i ⊆ y then 1 else 2) * wt P s y := prod_insert hi
      have ua (y) := untouched P s y a (fun j hj => (miss j hj).1)
      have ub (y) := untouched P s y b (fun j hj => (miss j hj).2)
      simp only [split,ua,ub,pi,insert_subset_iff,singleton_subset_iff]
      simp [ne,ne.symm,ax,bx]
      ring
    rw [total,sz,card_insert_of_notMem hi,pow_succ,pow_succ,pow_succ,pow_succ]
    linarith only [congrArg (fun k : ℕ => 28*k) old]

end Row

/-- Rational 1/4-binomial certificate, for q=16l, allowing two omitted columns. -/
theorem dyadic_tilt {l : ℕ} (hl : 1 ≤ l) :
    2^(l-1) * 2^(2*l) * 7^(16*l-2) ≤ 8^(16*l-2) := by
  induction l, hl using Nat.le_induction with
  | base => decide
  | succ l h ih =>
    have v : 2 * 2^2 * 7^16 ≤ 8^16 := by decide
    have z := Nat.mul_le_mul ih v
    rw [show l+1-1=l-1+1 by omega,show 2*(l+1)=2*l+2 by omega,
      show 16*(l+1)-2=16*l-2+16 by omega]
    rw [pow_add,pow_add,pow_add,pow_add]
    ring_nf at z ⊢
    exact z

section Bounds
variable {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]

theorem self_mass (A : Finset (Finset α)) (t : ℕ)
    (bad : 2^t * (univ \ A).card ≤ 2^(Fintype.card α)) :
    1 - 1 / (2:ℝ)^t ≤ mass A := by
  have sz : (univ \ A).card + A.card = 2^(Fintype.card α) := by
    rw [card_sdiff_add_card_eq_card (subset_univ A),card_univ,Fintype.card_finset]
  have e : ((univ \ A).card:ℝ) + A.card = 2^(Fintype.card α) := by exact_mod_cast sz
  have h : (2:ℝ)^t * (univ \ A).card ≤ 2^(Fintype.card α) := by exact_mod_cast bad
  unfold mass
  field_simp
  linarith only [h,congrArg (fun a : ℝ => 2^t * a) e]

/-- A designated end band of at least t cells is hit with probability at least 1−2⁻ᵗ. -/
theorem hit_end (D : Finset α) (t : ℕ) (size : t ≤ D.card) :
    let A := univ.filter fun x : Finset α => (D ∩ x).Nonempty
    IsUpperSet (A : Set (Finset α)) ∧ 1 - 1/(2:ℝ)^t ≤ mass A := by
  intro A
  constructor
  · intro a b h ha
    obtain ⟨u,hu⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _,u,mem_inter.mpr
      ⟨(mem_inter.mp hu).1,h (mem_inter.mp hu).2⟩⟩
  · apply self_mass
    have bound : (univ \ A) ⊆ (univ \ D).powerset := by
      intro x hx
      apply mem_powerset.mpr
      intro u hu
      exact mem_sdiff.mpr ⟨mem_univ _,fun hd =>
        (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,u,mem_inter.mpr ⟨hd,hu⟩⟩)⟩
    have sz := card_sdiff_add_card_eq_card (subset_univ D)
    rw [card_univ] at sz
    apply (Nat.mul_le_mul_left (2^t) (card_le_card bound)).trans
    rw [card_powerset,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem paired_quota (P : ι → Finset α) (s : Finset ι) {l : ℕ} (hl : 1 ≤ l)
    (size : s.card = 16*l - 2)
    (two : ∀ i ∈ s, (P i).card = 2)
    (ind : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (P i) (P j)) :
    let A := univ.filter fun x : Finset α => 2*l ≤ (s.filter fun i => P i ⊆ x).card
    IsUpperSet (A : Set (Finset α)) ∧ 1 - 1/(2:ℝ)^(l-1) ≤ mass A := by
  intro A
  constructor
  · intro a b h ha
    refine mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2.trans (card_le_card ?_)⟩
    intro i hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2.trans h⟩
  · apply self_mass
    let bad := univ \ A
    have bound (x) (hx : x ∈ bad) : 2^s.card ≤ wt P s x * 2^(2*l) := by
      have small : (s.filter fun i => P i ⊆ x).card < 2*l :=
        lt_of_not_ge fun e => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,e⟩)
      rw [← wt_hits P s x]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) small.le)
    have h : bad.card * 2^s.card ≤ (∑ x ∈ (univ : Finset α).powerset, wt P s x) * 2^(2*l) := by
      rw [sum_mul,← smul_eq_mul,← sum_const]
      apply (sum_le_sum bound).trans
      exact sum_le_sum_of_subset_of_nonneg
        (fun x _ => mem_powerset.mpr (subset_univ _)) (fun _ _ _ => Nat.zero_le _)
    have a := weighted_pairs P s univ two ind (fun _ _ => subset_univ _)
    rw [card_univ] at a
    have z := dyadic_tilt hl
    rw [← size] at z
    apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos (n:=s.card) (by decide : 0 < 8))
    change 8^s.card * (2^(l-1) * bad.card) ≤ _
    calc
      _ = 2^(l-1) * 4^s.card * (bad.card * 2^s.card) := by
        rw [show 8=(4:ℕ)*2 from rfl,mul_pow]
        ring
      _ ≤ _ := Nat.mul_le_mul_left _ h
      _ = (2^(l-1)*2^(2*l)*7^s.card) * 2^(Fintype.card α) := by
        rw [mul_assoc,← mul_assoc (4^s.card),a]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ z

end Bounds

/-- Explicit parameters, chosen to absorb both losses even when the
required fraction of distinct subsets tends to zero. -/
theorem parameters (a b : ℕ) :
    let l := a + 2*b + 48
    let q := 16*l
    let w := 2^(l-4)
    let x := 1 / (2:ℝ)^(l-1)
    2^b * q ≤ (w : ℕ) ∧ 2^a ≤ w ∧ 0 ≤ x ∧ x ≤ 1 ∧ 4*(w:ℝ)*x ≤ 1/2 := by
  intro l q w x
  have s : 48 ≤ l := by unfold l; omega
  have z : a+b+1 ≤ 2^(a+b) := Nat.lt_two_pow_self
  have u : l ≤ 2^(a+b+6) := by
    rw [pow_add]
    norm_num
    unfold l
    omega
  refine ⟨?_,Nat.pow_le_pow_right (by decide) (by unfold l; omega),?_,?_,?_⟩
  · unfold q
    have h := Nat.mul_le_mul_left (2^b) (Nat.mul_le_mul_left 16 u)
    apply h.trans
    rw [show 16 = (2:ℕ)^4 by decide,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold l; omega)
  · unfold x
    positivity
  · exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  · unfold w x
    push_cast
    rw [show l-1=l-4+3 by omega,pow_add]
    field_simp
    norm_num

section Simultaneous
variable {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]

/-- Simultaneous bound using only monotonicity and a local cost per event. -/
theorem density_and_rows (a b p : ℕ) (events : ι → Finset (Finset α)) (s : Finset ι)
    (cap : s.card ≤ 4*Fintype.card α)
    (size : Fintype.card α ≤ 2^b*(16*(a+2*b+48))*p)
    (good : ∀ i ∈ s, IsUpperSet (events i : Set (Finset α)))
    (often : ∀ i ∈ s, 1-1/(2:ℝ)^(a+2*b+48-1) ≤ mass (events i)) :
    (1/2:ℝ)^p ≤ mass (satisfy events s) ∧
    (1/2:ℝ)^(Fintype.card α) ≤ mass (satisfy events s)^(2^a) := by
  obtain ⟨w,c,h,d,g⟩ := parameters a b
  exact dual_budget events s cap (size.trans (Nat.mul_le_mul_right p w)) c _ h d g good often

/-- A certificate may consist of hit tests and pair quotas in any combination.
Pairs must be disjoint within a test only. -/
theorem certify (a b p : ℕ) (events : ι → Finset (Finset α)) (s : Finset ι)
    (cap : s.card ≤ 4*Fintype.card α) (size : Fintype.card α ≤ 2^b*(16*(a+2*b+48))*p)
    (cert : ∀ i ∈ s,
      (∃ D : Finset α, a+2*b+48-1 ≤ D.card ∧
        events i = univ.filter (fun x : Finset α => (D ∩ x).Nonempty)) ∨
      (∃ P : (Fin (16*(a+2*b+48)-2)) → Finset α,
        (∀ j, (P j).card = 2) ∧ (∀ j k, j ≠ k → Disjoint (P j) (P k)) ∧
        events i = univ.filter (fun x : Finset α =>
          2*(a+2*b+48) ≤ (univ.filter fun j => P j ⊆ x).card))) :
    (1/2:ℝ)^p ≤ mass (satisfy events s) ∧
    (1/2:ℝ)^(Fintype.card α) ≤ mass (satisfy events s)^(2^a) := by
  have all (i) (hi : i ∈ s) : IsUpperSet (events i : Set (Finset α)) ∧
      1 - 1/(2:ℝ)^(a+2*b+48-1) ≤ mass (events i) := by
    rcases cert i hi with ⟨D,h,e⟩|⟨P,h,g,e⟩
    · rw [e]
      exact hit_end D _ h
    · rw [e]
      exact paired_quota P univ (by omega : 1 ≤ a+2*b+48) (by simp)
        (fun j _ => h j) (fun j _ k _ => g j k)
  exact density_and_rows a b p events s cap size (fun i hi => (all i hi).1)
    (fun i hi => (all i hi).2)

end Simultaneous

/-- Version for a prescribed-order prefix. The ambient board can be
larger than the set of variables, e.g. only the outside positions. -/
theorem history_mass {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (a p m : ℕ) (events : ι → Finset (Finset α)) (s : Finset ι)
    (cap : s.card ≤ 4*m) (size : m ≤ 2^a*p)
    (good : ∀ i ∈ s, IsUpperSet (events i : Set (Finset α)))
    (often : ∀ i ∈ s, 1-1/(2:ℝ)^(a+3) ≤ mass (events i)) :
    (1/2:ℝ)^p ≤ mass (satisfy events s) ∧
    (1/2:ℝ)^m ≤ mass (satisfy events s)^(2^a) := by
  apply dual_budget events s cap size le_rfl _ (by positivity) _ _ good often
  · exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  · push_cast
    rw [pow_add]
    field_simp
    norm_num

theorem external_count {p u d k G L : ℕ}
    (large : p+2 ≤ u)
    (good : (1/2:ℝ)^p ≤ (G:ℝ)/2^(k+u+d))
    (lost : L ≤ 2^(k+1)*2^d) :
    2^(k+u+d) ≤ 2^(p+1) * (G-L) := by
  have z : 2^(p+1)*L ≤ 2^(k+u+d) := by
    apply (Nat.mul_le_mul_left _ lost).trans
    rw [← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have x : (2:ℝ)^(k+u+d) ≤ 2^p * (G:ℝ) := by
    rw [div_pow,one_pow,div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at good
    exact good
  have t : 2^(k+u+d) ≤ 2^p * G := by exact_mod_cast x
  rw [Nat.mul_sub]
  rw [pow_succ] at z ⊢
  have e : 2^(k+u+d) + 2^p*2*L ≤ 2^p*2*G := by linarith only [t,z]
  omega

/-- Numerical transfer to the cross-multiplied ratio. The assumptions
refer only to mask counts, row choices and marked excess, not to R. -/
theorem ratio_bound {p u d k G L O S B l : ℕ} (large : p+2 ≤ u)
    (box : B = 2^(k+u+d))
    (good : (1/2:ℝ)^p ≤ (G:ℝ)/2^(k+u+d))
    (lost : L ≤ 2^(k+1)*2^d)
    (choices : (G-L)*(2*l)^p ≤ O) (surplus : S ≤ B) :
    l^p * (2*B+S) ≤ 3*(2*O) := by
  have z : B ≤ 2^(p+1)*(G-L) := by rw [box]; exact external_count large good lost
  have h : B*l^p ≤ 2*O := by
    calc
      _ ≤ _ := Nat.mul_le_mul_right (l^p) z
      _ = 2*((G-L)*(2*l)^p) := by rw [mul_pow,pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ choices
  linarith only [h,Nat.mul_le_mul_right (l^p) surplus]

/-- With at least one active row the quantitative bound forces a violation. -/
theorem violates {p l O S B : ℕ} (row : 1 ≤ p) (scale : 4 ≤ l)
    (pos : 0 < B) (h : l^p * (2*B+S) ≤ 3*(2*O)) : 2*B+S < 2*O := by
  have t : 4 ≤ l^p := scale.trans (by simpa using Nat.pow_le_pow_right (by omega : 0 < l) row)
  linarith only [pos,h,Nat.mul_le_mul_right (2*B+S) t]

section Weighted
variable {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]

theorem weighted_intersection (events : ι → Finset (Finset α)) (s : Finset ι)
    (price : ι → ℕ) (z : ℝ) (hz : 0 ≤ z)
    (good : ∀ i ∈ s, IsUpperSet (events i : Set (Finset α)))
    (often : ∀ i ∈ s, z^(price i) ≤ mass (events i)) :
    z^(∑ i ∈ s, price i) ≤ mass (satisfy events s) := by
  induction s using Finset.induction_on with
  | empty => simp [satisfy,mass,Fintype.card_finset]
  | @insert i s hi ih =>
    have inc : IsUpperSet (satisfy events s : Set (Finset α)) := by
      intro a b h ha
      apply mem_filter.mpr
      exact ⟨mem_univ _, fun j hj =>
        good j (mem_insert_of_mem hj) h ((mem_filter.mp ha).2 j hj)⟩
    have eq : satisfy events (insert i s) = events i ∩ satisfy events s := by
      ext m
      simp [satisfy]
    rw [eq,sum_insert hi,pow_add]
    have g := good i (mem_insert_self _ _)
    have h := often i (mem_insert_self _ _)
    have t := ih (fun j hj => good j (mem_insert_of_mem hj))
      (fun j hj => often j (mem_insert_of_mem hj))
    exact (mul_le_mul h t (pow_nonneg hz _) ((pow_nonneg hz _).trans h)).trans
      (mass_mono _ _ g inc)

/-- A short segment costs a copies of the regular test, without an
independence requirement. -/
theorem price_lemma (a : ℕ) {x : ℝ} (hx : 0 ≤ x) (hy : x ≤ 1) (hz : a*x ≤ 1) :
    (1-x)^a ≤ 1 - a*x/2 := by
  have h1 := one_add_mul_le_pow (by linarith : -2 ≤ x) a
  have h2 : (1-x)^a * (1+(a:ℝ)*x) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left h1 (pow_nonneg (sub_nonneg.mpr hy) a)).trans
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg x])
  have pos : 0 < 1+(a:ℝ)*x := by positivity
  apply le_of_mul_le_mul_right _ pos
  apply h2.trans
  have b := mul_nonneg (show 0 ≤ (a:ℝ)*x by positivity) (sub_nonneg.mpr hz)
  linarith only [b]

theorem segment_test (a j : ℕ) (hj : 2^j ≤ a) (g : ℕ) (hg : g+j=a+10)
    (D : Finset α) (size : g ≤ D.card) :
    let A := univ.filter fun x : Finset α => (D ∩ x).Nonempty
    IsUpperSet (A : Set (Finset α)) ∧
    (1 - 1/(2:ℝ)^(a+4))^a ≤ mass A := by
  intro A
  obtain ⟨i,h⟩ := hit_end D _ size
  refine ⟨i,le_trans ?_ h⟩
  have b : (a:ℝ) ≤ 2^(a+4) := by
    exact_mod_cast (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show a ≤ a+4 by omega)))
  have d : (a:ℝ)*(1/(2:ℝ)^(a+4)) ≤ 1 := by
    rw [← mul_div_assoc,mul_one]
    exact div_le_one_of_le₀ b (by positivity)
  have c := price_lemma a (by positivity : (0:ℝ) ≤ 1/(2:ℝ)^(a+4))
    (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)) d
  apply c.trans
  apply sub_le_sub_left
  have num : 2^(a+4)*2 ≤ (a:ℝ)*2^g := by
    have m : 2^j ≤ (a:ℝ) := by exact_mod_cast hj
    apply le_trans _ (mul_le_mul_of_nonneg_right m (show (0:ℝ) ≤ 2^g by positivity))
    rw [← pow_succ,← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  field_simp
  linarith only [num]

theorem long_history_mass (a p m : ℕ) (events : ι → Finset (Finset α)) (s : Finset ι)
    (price : ι → ℕ) (cap : ∑ i ∈ s, price i ≤ 8*m) (size : m ≤ 2^a*p)
    (good : ∀ i ∈ s, IsUpperSet (events i : Set (Finset α)))
    (often : ∀ i ∈ s, (1-1/(2:ℝ)^(a+4))^(price i) ≤ mass (events i)) :
    (1/2:ℝ)^p ≤ mass (satisfy events s) ∧
    (1/2:ℝ)^m ≤ mass (satisfy events s)^(2^a) := by
  let x := 1/(2:ℝ)^(a+4)
  have h : 0 ≤ x := by unfold x; positivity
  have u : x ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  have f : ((8*2^a : ℕ):ℝ)*x ≤ 1/2 := by
    unfold x
    push_cast
    rw [pow_add]
    field_simp
    norm_num
  have t := weighted_intersection events s price (1-x) (by linarith) good often
  constructor
  · apply le_trans _ t
    exact block_loss x h u _ _ _ (by rw [mul_assoc]; exact cap.trans (Nat.mul_le_mul_left _ size)) f
  · apply le_trans _ (pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr u) _) t (2^a))
    rw [← pow_mul]
    apply block_loss x h u (8*2^a) _ _ _ f
    exact (Nat.mul_le_mul_right _ cap).trans (le_of_eq (by ring))

end Weighted

/-- Arithmetic of the critical construction. Four segments share one
high-grid row. Two boundary segments deliberately have no low marker. -/
theorem room (a j r : ℕ) (aa : 48 ≤ a) (aj : 8*j ≤ a)
    (s q g : ℕ) (sq : q = 16*(a+48)) (gap : g+j = a+10)
    (fits : 4*s*(g+538) ≤ r) (big : q^2 ≤ 4*s) :
    let p := (4*s + q-1) / q
    let L := 4*s-2
    let D := 2*p*q-2
    let e := 268*D-2
    q ≤ p ∧ 2*L ≤ D ∧ e + L + s*(4*g) + 1 ≤ r ∧
    e ≤ 537*(4*s) ∧ 4*s*a ≤ 2*r ∧ 4*(a+4) ≤ s ∧ 3*(a+4) ≤ 4*g := by
  intro p L D e
  have pos : 768 ≤ q := by omega
  have h : q*q ≤ 4*s := by simpa only [pow_two] using big
  have hi : p*q ≤ 4*s + q - 1 := Nat.div_mul_le_self _ _
  have lo : 4*s ≤ p*q := by
    have split := Nat.mod_add_div (4*s+q-1) q
    have mod := Nat.mod_lt (4*s+q-1) (show q > 0 by omega)
    rw [mul_comm q] at split
    unfold p
    omega
  have pq : q ≤ p := Nat.le_of_mul_le_mul_right (h.trans lo) (by omega)
  have small : 536*q ≤ 4*s := (Nat.mul_le_mul_right q (by omega : 536 ≤ q)).trans h
  have b : e ≤ 537*(4*s) := by unfold e D; rw [mul_assoc 2 p q]; omega
  have v := Nat.mul_le_mul_left (4*s) (show a ≤ 2*g by omega)
  rw [mul_add] at fits
  refine ⟨pq,?_,?_,b,?_,?_,?_⟩
  · unfold L D
    rw [mul_assoc 2 p q]
    omega
  · unfold L
    have bigs : 0 < s := by omega
    linarith only [b,fits,show 4*s-2+1 ≤ 4*s by omega]
  · linarith only [v,fits,Nat.zero_le s]
  · omega
  · omega

theorem prefix_prices (a g s r : ℕ) (gap : a ≤ 2*g)
    (room : 4*s*g ≤ r) (ordinary : ℕ) (oc : ordinary ≤ 4*r) :
    ordinary + 4*s*a ≤ 8*r := by
  have b := Nat.mul_le_mul_left (4*s) gap
  linarith only [b,room,oc,Nat.zero_le r]

/-- Lower bound from a collection of distinct prefix/suffix choices after
discarding all prefix types obtainable using the old peak-free word. -/
theorem good_external {α ι : Type} [Fintype α] [DecidableEq α] [DecidableEq ι]
    (a p n k u d q : ℕ) (events : ι → Finset (Finset α))
    (s : Finset ι) (price : ι → ℕ)
    (cap : ∑ i ∈ s, price i ≤ 8*n) (size : n ≤ 2^a*p)
    (good : ∀ i ∈ s, IsUpperSet (events i : Set (Finset α)))
    (often : ∀ i ∈ s, (1-1/(2:ℝ)^(a+4))^(price i) ≤ mass (events i))
    (dim : Fintype.card α = k+u+d)
    (large : p+2 ≤ u) (scale : 4 ≤ q) (rows : 1 ≤ p)
    (L O S B : ℕ) (box : B = 2^(k+u+d))
    (lost : L ≤ 2^(k+1)*2^d)
    (choices : ((satisfy events s).card-L)*(2*q)^p ≤ O) (surplus : S ≤ B) :
    q^p * (2*B+S) ≤ 3*(2*O) ∧ 2*B+S < 2*O := by
  have g := (long_history_mass a p n events s price cap size good often).1
  unfold mass at g
  rw [dim] at g
  have r := ratio_bound large box g lost choices surplus
  exact ⟨r,violates rows scale (by rw [box]; positivity) r⟩

end DenseMasks

#print axioms DenseMasks.mass_mono
#print axioms DenseMasks.conjunction
#print axioms DenseMasks.block_loss
#print axioms DenseMasks.dual_budget
#print axioms DenseMasks.untouched
#print axioms DenseMasks.wt_hits
#print axioms DenseMasks.weighted_pairs
#print axioms DenseMasks.dyadic_tilt
#print axioms DenseMasks.self_mass
#print axioms DenseMasks.hit_end
#print axioms DenseMasks.paired_quota
#print axioms DenseMasks.parameters
#print axioms DenseMasks.density_and_rows
#print axioms DenseMasks.certify
#print axioms DenseMasks.history_mass
#print axioms DenseMasks.external_count
#print axioms DenseMasks.ratio_bound
#print axioms DenseMasks.violates
#print axioms DenseMasks.weighted_intersection
#print axioms DenseMasks.price_lemma
#print axioms DenseMasks.segment_test
#print axioms DenseMasks.long_history_mass
#print axioms DenseMasks.room
#print axioms DenseMasks.prefix_prices
#print axioms DenseMasks.good_external
