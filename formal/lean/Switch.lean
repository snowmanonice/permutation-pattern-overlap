-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 snowmanonice
import Bridge
import Zones

-- The forbidden state in a selected exchange zone can always be changed
-- without changing the actual SamePattern code of the selected word.
open OMA.S_oeis_a371823 OMA.R_oeis_a371823_R2_H2_R2 Finset
open OverlapMultiplicity DeletionEncoding PatternExchange ExchangeZones PatternGeometry
open scoped Classical

namespace MultiplicityTheorem
variable {n m L : ℕ} {F : List ℕ → List ℕ}

def shift (a b i : Fin n) := if i = a then b else i

theorem switch_order (f : Fin n → Fin n) {a b i j : Fin n}
    (hi : i ≠ a → i ∉ strip f a b) (hj : j ≠ a → j ∉ strip f a b) :
    f (shift a b i) < f (shift a b j) ↔ f i < f j := by
  by_cases e : i = a
  · subst i
    by_cases k : j = a
    · subst j; simp
    have h := hj k
    simp only [strip,mem_filter,mem_univ,true_and] at h
    simp only [shift,if_true,if_neg k,Fin.lt_def]
    omega
  · by_cases k : j = a
    · subst j
      have h := hi e
      simp only [strip,mem_filter,mem_univ,true_and] at h
      simp only [shift,if_true,if_neg e,Fin.lt_def]
      omega
    · simp only [shift,if_neg e,if_neg k]

theorem switch_same {y : Fin n → Fin n} (hf : ∀ x z, F x = F z ↔ SamePattern x z)
    (p : Pair n) (X : Points n) (bad : X ∩ zone y p = {p.1}) :
    F (word y (overwrite (zone y p) X {p.2})) = F (word y X) := by
  have c : p.1 ∈ X ∩ zone y p := by rw [bad]; simp
  have outside {i} (h : i ∈ X) (e : i ≠ p.1) : i ∉ zone y p := by
    intro u
    have v := mem_inter.mpr ⟨h,u⟩
    rw [bad] at v
    exact e (mem_singleton.mp v)
  let g := shift p.1 p.2
  have im : X.image g = overwrite (zone y p) X {p.2} := by
    ext i
    rw [overwrite,mem_union,mem_singleton]
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      by_cases eq : j = p.1
      · exact Or.inr (by simp [g,shift,eq])
      · exact Or.inl (by simpa [g,shift,eq] using mem_sdiff.mpr ⟨hj,outside hj eq⟩)
    · rintro (h|rfl)
      · obtain ⟨hx,hz⟩ := mem_sdiff.mp h
        have e : i ≠ p.1 := fun r => hz (r.symm ▸ (mem_inter.mp c).2)
        exact mem_image.mpr ⟨i,hx,by simp [g,shift,e]⟩
      · exact mem_image.mpr ⟨p.1,(mem_inter.mp c).1,by simp [g,shift]⟩
  let f := X.orderEmbOfFin rfl
  have old : univ.image f = X := image_orderEmbOfFin_univ _ _
  have inX (i) : f i ∈ X := X.orderEmbOfFin_mem rfl i
  have pos (i) (h : f i ≠ p.1) : f i ∉ strip id p.1 p.2 :=
    fun u => outside (inX i) h (mem_union_left _ u)
  have val (i) (h : f i ≠ p.1) : f i ∉ strip y p.1 p.2 :=
    fun u => outside (inX i) h (mem_union_right _ u)
  have inc : StrictMono (g ∘ f) := by
    intro i j lt
    exact (switch_order id (pos i) (pos j)).mpr (f.strictMono lt)
  let v := OrderEmbedding.ofStrictMono (g ∘ f) inc
  have next : univ.image v = overwrite (zone y p) X {p.2} := by
    change univ.image (g ∘ f) = _
    rw [← image_image,old,im]
  calc
    _ = F (word y (univ.image v)) := congrArg (fun w => F (word y w)) next.symm
    _ = F (word y (univ.image f)) := (same_word hf y v f).mpr fun i j =>
      switch_order y (val i) (val j)
    _ = _ := congrArg (fun w => F (word y w)) old

theorem scaled_product {α : Type} (s : Finset α) (d : α → ℕ) (b : ℕ)
    (lim : ∀ i ∈ s, d i ≤ b) :
    (∏ i ∈ s, (2^(d i)-1 : ℕ)) * (2^b)^s.card ≤
      (∏ i ∈ s, (2^(d i) : ℕ)) * (2^b-1)^s.card := by
  have a : ∀ i ∈ s, (2^(d i)-1 : ℕ)*2^b ≤ 2^(d i)*(2^b-1) := by
    intro i hi
    have v := Nat.pow_le_pow_right (show 0 < (2:ℕ) by decide) (lim i hi)
    rw [Nat.sub_mul, Nat.mul_sub, one_mul, mul_one]
    omega
  simpa only [prod_mul_distrib,prod_const] using prod_le_prod' a

theorem density_loss {y : Fin n → Fin n} (hf : ∀ x z, F x = F z ↔ SamePattern x z)
    (inj : Function.Injective y) (π : List ℕ)
    (hn : π.length = n) (hy : ∀ i, π.get i = label y (Fin.cast hn i))
    (I : Finset (Pair n)) (hI : ∀ p ∈ I, near y L p)
    (sep : ∀ p ∈ I, ∀ q ∈ I, p ≠ q → Disjoint (zone y p) (zone y q)) :
    (deck F π).card * ((2:ℕ)^(2*L))^I.card ≤ 2^n * (2^(2*L)-1)^I.card := by
  let g := fun X => F (word y X)
  let W := (univ : Finset (Fin n)).powerset
  let bad : Pair n → Finset (Fin n) := fun p => {p.1}
  have sub : deck F π ⊆ W.image g := by
    intro t ht
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ht
    obtain ⟨X,rfl⟩ := subword π y hn hy (List.mem_sublists.mp (List.mem_toFinset.mp hv))
    exact mem_image.mpr ⟨X,mem_powerset.mpr (subset_univ _),rfl⟩
  have s : ∀ p ∈ I, bad p ⊆ zone y p := by
    intro p _
    exact singleton_subset_iff.mpr (mem_union_left _ (by simp [strip]))
  have v := disjoint_product (g:=g) (U:=univ) (fun p _ => subset_univ _) sep s
    (fun p hp X _ hx => ⟨{p.2},singleton_subset_iff.mpr
      (mem_union_left _ (by simp [strip])),by simpa [bad] using (hI p hp).1.symm,
      switch_same hf p X hx⟩)
  rw [card_univ,Fintype.card_fin] at v
  have d := scaled_product I (fun p => (zone y p).card) (2*L)
    (fun p hp => zone_count inj (hI p hp))
  let Q := ∏ p ∈ I, (2:ℕ)^(zone y p).card
  have pos : 0 < Q := prod_pos fun _ _ => by positivity
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [mul_right_comm]
  apply (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right Q (card_le_card sub)).trans v)).trans
  rw [mul_assoc]
  apply (Nat.mul_le_mul_left _ d).trans
  rw [mul_comm Q,← mul_assoc]

end MultiplicityTheorem

#print axioms MultiplicityTheorem.switch_order
#print axioms MultiplicityTheorem.switch_same
#print axioms MultiplicityTheorem.scaled_product
#print axioms MultiplicityTheorem.density_loss
