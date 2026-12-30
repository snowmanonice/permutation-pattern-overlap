-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 snowmanonice
import Finite
import Capacity
-- Relate increasing order on the smallest values to the platform's deck.
open OMA.S_oeis_a371823 OMA.R_oeis_a371823_R2_H2_R2 Finset
open OverlapMultiplicity PatternExchange ExchangeZones PatternGeometry MultiplicityTheorem OrderCapacity
open scoped Classical
namespace OrderApplication
variable {n L : ℕ} {F : List ℕ → List ℕ}

def ends (s : ℕ → Fin n) (i : ℕ) : Pair n := (s (i+1),s i)
def gap (s : ℕ → Fin n) (i : ℕ) : ℕ := (s (i+1)).val - (s i).val

theorem zone_inside {y : Fin n → Fin n} (inj : Function.Injective y)
    (s : ℕ → Fin n) (i : ℕ) (_h : s i < s (i+1))
    (a : (y (s i)).val = i) (b : (y (s (i+1))).val = i+1) :
    zone y (ends s i) = strip id (s (i+1)) (s i) := by
  unfold zone ends
  apply Finset.union_eq_left.mpr
  intro z hz
  change z ∈ strip y (s (i+1)) (s i) at hz
  change z ∈ strip id (s (i+1)) (s i)
  have hz' := (Finset.mem_filter.mp hz).2
  apply Finset.mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  simp only [id_eq]
  have u : z = s i ∨ z = s (i+1) := by
    have v : (y z).val = (y (s i)).val ∨ (y z).val = (y (s (i+1))).val := by omega
    exact v.imp (fun t => inj (Fin.ext t)) (fun t => inj (Fin.ext t))
  rcases u with rfl|rfl <;> omega

theorem gap_sum (s : ℕ → Fin n) (ord : ∀ i j, i < j → j < L → s i < s j)
    (a : ℕ) (ha : a ≤ L-1) :
    (∑ i ∈ range a, gap s i) + (s 0).val = (s a).val := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_range_succ]
    have t := ih (by omega)
    have u := ord a (a+1) (by omega) (by omega)
    unfold gap at *
    omega

theorem discount (N : ℕ) (I : Finset ℕ) (w g : ℕ → ℕ)
    (hw : ∀ i ∈ I, w i ≤ g i + 1)
    (count : N * (∏ i ∈ I, (2:ℕ)^(w i)) ≤ 2^n * (∏ i ∈ I, (2^(w i)-1:ℕ))) :
    (N:ℝ) / 2^n ≤ ∏ i ∈ I, (1-cost (g i)) := by
  have cast (i : ℕ) : (((2^(w i)-1:ℕ):ℝ)) = 2^(w i)-1 := by
    rw [Nat.cast_sub (show 1 ≤ (2:ℕ)^w i from Nat.pow_pos (by decide))]
    push_cast
    rfl
  have xx := (Nat.cast_le (α:=ℝ)).mpr count
  simp only [Nat.cast_mul,Nat.cast_prod,cast,Nat.cast_pow,Nat.cast_ofNat] at xx
  let v := ∏ i ∈ I, (2:ℝ)^w i
  have vp : 0 < v := prod_pos (fun _ _ => by positivity)
  rw [div_le_iff₀ (by positivity : (0:ℝ)<2^n),mul_comm]
  apply le_of_mul_le_mul_right _ vp
  apply xx.trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold v
  rw [← prod_mul_distrib]
  refine prod_le_prod (fun i _ => sub_nonneg.mpr (one_le_pow₀ (by norm_num))) ?_
  intro i hi
  rw [sub_mul,one_mul]
  apply sub_le_sub_left
  unfold cost
  rw [one_div,inv_mul_le_iff₀ (by positivity),mul_one]
  exact pow_le_pow_right₀ (by norm_num) (hw i hi)

theorem parity_product (hf : ∀ x z, F x = F z ↔ SamePattern x z)
    {y : Fin n → Fin n} (inj : Function.Injective y) (π : List ℕ)
    (hn : π.length = n) (hy : ∀ i, π.get i = label y (Fin.cast hn i))
    (s : ℕ → Fin n) (ord : ∀ i j, i < j → j < L → s i < s j)
    (lab : ∀ i, i < L → (y (s i)).val = i)
    (I : Finset ℕ) (bound : ∀ i ∈ I, i < L-1)
    (par : ∀ i ∈ I, ∀ j ∈ I, i%2 = j%2) :
    ((deck F π).card:ℝ) / 2^n ≤ ∏ i ∈ I, (1-cost (gap s i)) := by
  let g := fun X => F (word y X)
  let W := (univ : Finset (Fin n)).powerset
  let bad : ℕ → Finset (Fin n) := fun i => {s (i+1)}
  let A := fun i => zone y (ends s i)
  have sub : deck F π ⊆ W.image g := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    obtain ⟨X,rfl⟩ := subword π y hn hy (List.mem_sublists.mp (List.mem_toFinset.mp hv))
    exact mem_image.mpr ⟨X,mem_powerset.mpr (subset_univ _),rfl⟩
  have lt (i) (h : i ∈ I) := ord i (i+1) (by omega) (by have := bound i h; omega)
  have eq (i) (h : i ∈ I) : A i = strip id (s (i+1)) (s i) :=
    zone_inside inj s i (lt i h) (lab i (by have := bound i h; omega))
      (lab _ (by have := bound i h; omega))
  have sep : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (A i) (A j) := by
    intro i hi j hj ne
    rw [eq i hi,eq j hj,disjoint_left]
    intro z f l
    have f1 := (Finset.mem_filter.mp f).2
    have l1 := (Finset.mem_filter.mp l).2
    simp only [id_eq] at f1 l1
    have := par i hi j hj
    have li := lt i hi
    have lj := lt j hj
    rcases lt_or_gt_of_ne ne with h|h
    · have c := ord (i+1) j (by omega) (by have := bound j hj; omega)
      omega
    · have c := ord (j+1) i (by omega) (by have := bound i hi; omega)
      omega
  have b : ∀ i ∈ I, bad i ⊆ A i := by
    intro i hi
    rw [eq i hi]
    exact singleton_subset_iff.mpr (by simp [strip])
  have v := disjoint_product (g:=g) (U:=univ) (fun _ _ => subset_univ _) sep b
    (fun i hi X _ hx => ⟨{s i},singleton_subset_iff.mpr
      (by rw [eq i hi]; simp [strip]),by simpa [bad] using (lt i hi).ne,
      switch_same hf (ends s i) X hx⟩)
  rw [card_univ,Fintype.card_fin] at v
  apply discount _ I (fun i => (A i).card) _ _ ((Nat.mul_le_mul_right _ (card_le_card sub)).trans v)
  intro i hi
  rw [eq i hi]
  apply strip_count id Function.injective_id
  have h := lt i hi
  simp only [gap,id_eq,Nat.dist]
  omega

/-- If the smallest L entries occur in increasing order, density alone
imposes a near-sharp constraint on L. Positions are zero-based, values one-based.
Use j = ceil(log₂ a), t = a-j. -/
theorem increasing_limit (hf : ∀ x z, F x = F z ↔ SamePattern x z)
    (π : List ℕ) (perm : IsPermOf n π)
    (s : ℕ → Fin n) (ord : ∀ i j, i < j → j < L → s i < s j)
    (lab : ∀ i, i < L → π.get (Fin.cast perm.1.symm (s i)) = i+1)
    (a t j : ℕ) (split : a = t+j) (large : 3 ≤ t) (lg : a ≤ 2^j)
    (dense : (1/2:ℝ)^n ≤ (((deck F π).card:ℝ) / 2^n)^(2^a)) :
    (t-3)*(L-1) ≤ n := by
  obtain ⟨y,inj,hy⟩ := labels perm
  have val : ∀ i, i < L → (y (s i)).val = i := by
    intro i hi
    have h := lab i hi
    rw [hy] at h
    simpa [label] using h
  let I := (range (L-1)).filter fun i => i%2 = 0
  let J := (range (L-1)).filter fun i => ¬ i%2 = 0
  have left := parity_product hf inj π perm.1 hy s ord val I
    (fun i h => mem_range.mp (mem_filter.mp h).1)
    (fun _ h _ u => (mem_filter.mp h).2.trans (mem_filter.mp u).2.symm)
  have right := parity_product hf inj π perm.1 hy s ord val J
    (fun i h => mem_range.mp (mem_filter.mp h).1)
    (fun _ h _ u => by
      have b := (mem_filter.mp h).2
      have c := (mem_filter.mp u).2
      omega)
  apply prescribed_upper (by positivity) dense (gap s) I J left right _ _ t j split large lg
  · have e : (∑ i ∈ I, gap s i)+(∑ i ∈ J, gap s i) = ∑ i ∈ range (L-1), gap s i :=
      sum_filter_add_sum_filter_not _ _ _
    rw [e]
    have d := gap_sum s ord (L-1) le_rfl
    have v := (s (L-1)).isLt
    omega
  · have e : I.card + J.card = (range (L-1)).card := card_filter_add_card_filter_not (fun i : ℕ => i%2 = 0)
    rw [card_range] at e
    omega

end OrderApplication

#print axioms OrderApplication.zone_inside
#print axioms OrderApplication.gap_sum
#print axioms OrderApplication.discount
#print axioms OrderApplication.parity_product
#print axioms OrderApplication.increasing_limit
