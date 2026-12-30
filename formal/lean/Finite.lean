-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 snowmanonice
import Switch
open OMA.S_oeis_a371823 OMA.R_oeis_a371823_R2_H2_R2 Finset
open OverlapMultiplicity DeletionEncoding PatternExchange ExchangeZones PatternGeometry
open scoped Classical
namespace MultiplicityTheorem
variable {n L : ℕ} {F : List ℕ → List ℕ}
theorem labels {π : List ℕ} (perm : IsPermOf n π) :
    ∃ y : Fin n → Fin n, Function.Injective y ∧ ∀ i, π.get i = label y (Fin.cast perm.1 i) := by
  have hlen := perm.1
  subst n
  have b (i : Fin π.length) : 1 ≤ π.get i ∧ π.get i ≤ π.length := perm.2.2 _ (List.get_mem _ _)
  let y : Fin π.length → Fin π.length := fun i => ⟨π.get i-1,by have := b i; omega⟩
  have eq (i) : π.get i = label y i := by change π.get i = π.get i -1+1; have := b i; omega
  refine ⟨y,?_,fun i => eq i⟩
  intro i j e
  exact (perm.2.1.get_inj_iff).mp ((eq i).trans ((congrArg (fun z : Fin π.length => z.val+1) e).trans (eq j).symm))

theorem joint_bound (hf : ∀ x y, F x = F y ↔ SamePattern x y)
    (A J C π : List ℕ) {m m' : ℕ} (hL : 0 < L)
    (perm : IsPermOf n π) (sub : (A++J++C).Sublist π)
    (lo : ∀ z ∈ A++J++C, z < m) (hi : ∀ z ∈ A++J++C, z < m') :
    ∃ r h : ℕ, h ≤ n ∧
      (deck F π).card * (2^(2*L))^r ≤ 2^n*(2^(2*L)-1)^r ∧
      ((deck F (A++m::(J++C)) ∩ deck F ((A++J)++m'::C)) \ deck F (A++J++C)).card ≤
        2^(A.length+C.length)*(2^(r*(8*L*L))*(((h+(n-h)/L).choose h)*((h+(n-h)/L).choose h))) := by
  obtain ⟨y,inj,hy⟩ := labels perm
  obtain ⟨I,E,hn,sep,size,exc⟩ := packing y inj L
  let d (k : ℕ) := (k+(n-k)/L).choose k
  obtain ⟨h,hh,cap⟩ := exists_max_image (range (n+1)) d ⟨0,by simp⟩
  refine ⟨I.card,h,Nat.le_of_lt_succ (mem_range.mp hh), density_loss hf inj π perm.1 hy I hn sep,?_⟩
  apply exterior_uniform hf A J C lo hi
  intro t
  have u : fibre F (A++J++C) t ⊆ fibre F π t := by
    intro z hz
    obtain ⟨hx,he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_sublists.mpr
      ((List.mem_sublists.mp (List.mem_toFinset.mp hx)).trans sub)),he⟩
  apply (card_le_card u).trans
  by_cases w : (fibre F π t).Nonempty
  · obtain ⟨v,hv⟩ := w
    obtain ⟨hsub,he⟩ := mem_filter.mp hv
    have ll := (List.mem_sublists.mp (List.mem_toFinset.mp hsub)).length_le
    have lk := (get_iff.mp ((hf _ _).mp he)).1
    have hl : t.length ≤ n := by rw [←lk,←perm.1]; exact ll
    have dd := cap _ (mem_range.mpr (Nat.lt_succ_of_le hl))
    exact (fibre_bound hf inj hL E exc π perm.1 hy t).trans (Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) size) (Nat.mul_le_mul dd dd))
  · rw [not_nonempty_iff_eq_empty.mp w,card_empty]
    exact Nat.zero_le _

end MultiplicityTheorem

#print axioms MultiplicityTheorem.labels
#print axioms MultiplicityTheorem.joint_bound
