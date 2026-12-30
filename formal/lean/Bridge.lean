-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 snowmanonice
import Encoding
import Exchange
import Overlap

-- The ordering encoded by the public SamePattern relation links the
-- finite-mask multiplicity and exchange arguments.
open OMA.S_oeis_a371823 OMA.R_oeis_a371823_R2_H2_R2 Finset
open OverlapMultiplicity DeletionEncoding PatternExchange
open scoped Classical

namespace PatternGeometry
variable {n m L : ℕ} {F : List ℕ → List ℕ}
abbrev Points (n : ℕ) := Finset (Fin n)
def label (y : Fin n → Fin n) (i : Fin n) := (y i).val + 1
def word (y : Fin n → Fin n) (X : Points n) :=
  List.ofFn fun i : Fin X.card => label y (X.orderEmbOfFin rfl i)

theorem image_word (y : Fin n → Fin n) (f : Fin m ↪o Fin n) :
    word y (univ.image f) = List.ofFn fun i : Fin m => label y (f i) := by
  have gen (X : Points n) (k : ℕ) (h : X.card = k) (g : Fin k ↪o Fin n)
      (hg : ∀ i, g i ∈ X) : word y X = List.ofFn fun i : Fin k => label y (g i) := by
    subst k
    rw [orderEmbOfFin_unique' rfl hg]
    rfl
  exact gen _ _ (by rw [card_image_of_injective _ f.injective,card_univ,Fintype.card_fin])
    f (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩)

theorem subword (π : List ℕ) (y : Fin n → Fin n)
    (hn : π.length = n) (hy : ∀ i, π.get i = label y (Fin.cast hn i))
    {v : List ℕ} (hv : v.Sublist π) :
    ∃ X : Points n, word y X = v := by
  subst n
  obtain ⟨f,hf⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hv
  refine ⟨univ.image f,?_⟩
  rw [image_word]
  have h : (fun i => label y (f i)) = v.get := by
    funext i
    exact (hf i |>.trans (hy _)).symm
  rw [h,List.ofFn_get]

theorem same_word (hf : ∀ x z, F x = F z ↔ SamePattern x z)
    (y : Fin n → Fin n) (f g : Fin m ↪o Fin n) :
    F (word y (univ.image f)) = F (word y (univ.image g)) ↔
      ∀ i j, y (f i) < y (f j) ↔ y (g i) < y (g j) := by
  rw [hf,image_word,image_word,get_iff]
  simp only [List.length_ofFn, true_and]
  have read (u : Fin m ↪o Fin n) (i : ℕ) (hi : i < m) :
      (List.ofFn fun j => label y (u j)).getD i 0 = (y (u ⟨i,hi⟩)).val + 1 := by
    rw [List.getD_eq_getElem _ _ (by simpa),List.getElem_ofFn]
    rfl
  constructor
  · intro h i j
    have v := h i.val j.val i.isLt j.isLt
    rw [read f _ i.isLt, read f _ j.isLt,read g _ i.isLt,read g _ j.isLt] at v
    exact (Nat.succ_lt_succ_iff.symm.trans v).trans Nat.succ_lt_succ_iff
  · intro h i j hi hj
    rw [read f _ hi,read f _ hj,read g _ hi,read g _ hj]
    exact (Nat.succ_lt_succ_iff.trans (h ⟨i,hi⟩ ⟨j,hj⟩)).trans Nat.succ_lt_succ_iff.symm

theorem shape_ranks (y : Fin n → Fin n) (inj : Function.Injective y) (f : Fin m ↪o Fin n) :
    ∃ p : Equiv.Perm (Fin m), ∀ i j, p i < p j ↔ y (f i) < y (f j) := by
  let W := univ.image fun i => y (f i)
  have h : W.card = m := by
    change (univ.image (y ∘ f)).card = m
    rw [card_image_of_injective _ (inj.comp f.injective),card_univ,Fintype.card_fin]
  let e := W.orderIsoOfFin h
  let u : Fin m → W := fun i => ⟨y (f i),mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
  let p := fun i => e.symm (u i)
  have b : Function.Bijective p := (Fintype.bijective_iff_injective_and_card p).mpr ⟨by
    intro i j h
    exact (inj.comp f.injective) (congrArg Subtype.val (e.symm.injective h)),rfl⟩
  refine ⟨Equiv.ofBijective p b,fun i j => ?_⟩
  exact e.symm.lt_iff_lt

theorem fibre_bound {y : Fin n → Fin n} (hf : ∀ x z, F x = F z ↔ SamePattern x z)
    (inj : Function.Injective y) (hL : 0 < L) (E : Points n)
    (exc : ∀ i j, Nat.dist i.val j.val < L → Nat.dist (y i).val (y j).val < L →
      i ≠ j → i ∈ E) (π : List ℕ)
    (hn : π.length = n) (hy : ∀ i, π.get i = label y (Fin.cast hn i))
    (t : List ℕ) :
    (fibre F π t).card ≤
      2^E.card * ((t.length+(n-t.length)/L).choose t.length *
        (t.length+(n-t.length)/L).choose t.length) := by
  let U := (univ : Finset (Points n)).filter fun X => F (word y X) = F t
  have bound : (fibre F π t).card ≤ U.card := by
    apply le_trans (b := (U.image (word y)).card) _ card_image_le
    refine card_le_card ?_
    intro v hv
    obtain ⟨h,e⟩ := mem_filter.mp hv
    obtain ⟨X,rfl⟩ := subword π y hn hy (List.mem_sublists.mp (List.mem_toFinset.mp h))
    exact mem_image.mpr ⟨X,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩
  refine bound.trans ?_
  by_cases h : U.Nonempty
  · let f : U → (Fin t.length ↪o Fin n) := fun X =>
      X.val.orderEmbOfFin (by
        have ht := (get_iff.mp ((hf _ _).mp (mem_filter.mp X.property).2)).1
        simpa [word] using ht)
    have rep (X) : univ.image (f X) = X.val := image_orderEmbOfFin_univ _ _
    let W := U.attach.image f
    have sz : W.card = U.card := by
      have injf : Function.Injective f := by
        intro X Z eq
        apply Subtype.ext
        exact (rep X).symm.trans ((congrArg (fun u : Fin t.length ↪o Fin n =>
          univ.image u) eq).trans (rep Z))
      unfold W
      rw [card_image_of_injective _ injf,card_attach]
    obtain ⟨X,hX⟩ := h
    let x : U := ⟨X,hX⟩
    obtain ⟨p,hp⟩ := shape_ranks y inj (f x)
    rw [← sz]
    refine count_embeddings hL y E exc p W ?_
    intro u hu
    obtain ⟨z,_,rfl⟩ := mem_image.mp hu
    have same : F (word y (univ.image (f x))) = F (word y (univ.image (f z))) := by
      rw [rep x,rep z]
      exact (mem_filter.mp x.property).2.trans (mem_filter.mp z.property).2.symm
    have hcmp := (same_word hf y _ _).mp same
    let v := fun i => y (f z (p.symm i))
    have mono : StrictMono v := by
      intro i j lt
      apply (hcmp _ _).mp
      apply (hp _ _).mp
      rwa [p.apply_symm_apply,p.apply_symm_apply]
    refine ⟨OrderEmbedding.ofStrictMono v mono,?_⟩
    intro i
    change _ = y (f z (p.symm (p i)))
    rw [p.symm_apply_apply]
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]
    exact Nat.zero_le _

end PatternGeometry

#print axioms PatternGeometry.image_word
#print axioms PatternGeometry.subword
#print axioms PatternGeometry.same_word
#print axioms PatternGeometry.shape_ranks
#print axioms PatternGeometry.fibre_bound
