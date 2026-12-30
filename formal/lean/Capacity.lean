-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 snowmanonice
import Mathlib.Combinatorics.SetFamily.HarrisKleitman
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

-- The sharp two-term upper estimate from products of disjoint exchanges.
open Finset
namespace OrderCapacity
variable {ι : Type}

noncomputable def cost (d : ℕ) : ℝ := 1 / 2^(d+1)

theorem budget {r a : ℕ} {ρ : ℝ} (pos : 0 ≤ ρ)
    (dense : (1/2:ℝ)^r ≤ ρ^(2^a))
    (g : ι → ℕ) (I : Finset ι)
    (exch : ρ ≤ ∏ i ∈ I, (1-cost (g i))) :
    (2:ℝ)^a * (∑ i ∈ I, cost (g i)) ≤ r := by
  have e : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.add_one_le_exp 1])
  have h : ρ ≤ Real.exp (∑ i ∈ I, -cost (g i)) := by
    apply exch.trans
    rw [Real.exp_sum]
    refine prod_le_prod ?_ ?_
    · intro i _
      apply sub_nonneg.mpr
      exact div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    · intro i _
      linarith only [Real.add_one_le_exp (-cost (g i))]
  have b := (pow_le_pow_left₀ (Real.exp_pos _).le e r).trans
    (dense.trans (pow_le_pow_left₀ pos h (2^a)))
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,Real.exp_le_exp,sum_neg_distrib] at b
  push_cast at b
  linarith only [b]

theorem tangent (g u : ℕ) :
    (u:ℝ)+1 ≤ g + (2:ℝ)^(u+1)*cost g := by
  unfold cost
  by_cases h : u < g
  · have a : (u:ℝ)+1 ≤ g := by exact_mod_cast h
    exact a.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
  have e : (v:ℝ)+1 ≤ 2^v := by exact_mod_cast (Nat.lt_two_pow_self (n := v))
  rw [show g+v+1=v+(g+1) by omega,pow_add,mul_assoc,mul_one_div_cancel (by positivity)]
  push_cast
  linarith

theorem parity_sum {r a : ℕ} {ρ : ℝ} (pos : 0 ≤ ρ)
    (dense : (1/2:ℝ)^r ≤ ρ^(2^a))
    (g : ι → ℕ) (I : Finset ι)
    (exch : ρ ≤ ∏ i ∈ I, (1-cost (g i)))
    (u j : ℕ) (split : a=u+j) :
    (2^j)*((u+1)*I.card) ≤ (2^j)*(∑ i ∈ I, g i)+2*r := by
  have h := budget pos dense g I exch
  have t := sum_le_sum (s:=I) fun i _ => tangent (g i) u
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at t
  rw [split,pow_add] at h
  have z : (2:ℝ)^j * (((u:ℝ)+1) * I.card) ≤
      2^j*(∑ i ∈ I, (g i:ℝ))+2*r := by
    rw [pow_succ] at t
    linarith only [mul_le_mul_of_nonneg_left t (show (0:ℝ) ≤ 2^j by positivity),h]
  exact_mod_cast z

/-- I,J encode alternating gaps between neighboring prescribed values.
The target contains the increasing order among the permitted prescriptions.
No Jensen inequality or logarithm is needed for the arithmetic step. -/
theorem prescribed_upper {r a L : ℕ} {ρ : ℝ} (pos : 0 ≤ ρ)
    (dense : (1/2:ℝ)^r ≤ ρ^(2^a))
    (g : ι → ℕ) (I J : Finset ι)
    (hI : ρ ≤ ∏ i ∈ I, (1-cost (g i)))
    (hJ : ρ ≤ ∏ i ∈ J, (1-cost (g i)))
    (span : (∑ i ∈ I, g i)+(∑ i ∈ J, g i) ≤ r)
    (many : L ≤ I.card+J.card+1)
    (u j : ℕ) (split : a=u+j) (large : 3 ≤ u) (log : a ≤ 2^j) :
    (u-3)*(L-1) ≤ r := by
  have x := parity_sum pos dense g I hI u j split
  have y := parity_sum pos dense g J hJ u j split
  have bound : 2^j * ((u+1)*(I.card+J.card)) ≤ (2^j+4)*r := by
    linarith only [x,y,Nat.mul_le_mul_left (2^j) span]
  have mul : (2^j+4)*(u-3) ≤ 2^j*(u+1) := by
    have m : u-3+3=u := by omega
    linarith only [congrArg ((2^j+4) * ·) m,show u ≤ 2^j by omega,Nat.zero_le 12]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^j+4 by omega)
  rw [← mul_assoc]
  exact (Nat.mul_le_mul mul (show L-1 ≤ I.card+J.card by omega)).trans
    ((le_of_eq (mul_assoc _ _ _)).trans bound)

end OrderCapacity

#print axioms OrderCapacity.budget
#print axioms OrderCapacity.tangent
#print axioms OrderCapacity.parity_sum
#print axioms OrderCapacity.prescribed_upper
