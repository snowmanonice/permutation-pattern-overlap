-- SPDX-License-Identifier: Apache-2.0
-- Copyright 2026 snowmanonice
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Dist
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

-- Quantize deletion counts rather than positions. Offset coding keeps all m
-- coordinates recognizable even if several gaps share the same quotient.
namespace DeletionEncoding
open Finset
open scoped Classical

variable {m n : ℕ}

theorem growth (f : Fin m ↪o Fin n) (a b : ℕ) (h : a+b < m) :
    (f ⟨a,by omega⟩).val+b ≤ (f ⟨a+b,h⟩).val := by
  induction b with
  | zero => simp
  | succ b ih =>
    have u := ih (by omega)
    have v := f.strictMono (show (⟨a+b,by omega⟩ : Fin m) < ⟨a+b.succ,h⟩ from
      Fin.lt_def.mpr (show a+b < a+b.succ by omega))
    exact Nat.succ_le_of_lt (lt_of_le_of_lt u (Fin.lt_def.mp v))

theorem baseline (f : Fin m ↪o Fin n) (i : Fin m) : i.val ≤ (f i).val := by
  have u := growth f 0 i.val (by omega)
  have eq : (⟨0+i.val,by omega⟩ : Fin m) = i := Fin.ext (Nat.zero_add _)
  rw [eq] at u
  exact (Nat.le_add_left _ _).trans u

theorem allowance (f : Fin m ↪o Fin n) (i : Fin m) :
    (f i).val - i.val ≤ n-m := by
  have u : (f i).val+(m-1-i.val) ≤ (f ⟨i.val+(m-1-i.val),by omega⟩).val :=
    growth f i.val (m-1-i.val) (by omega)
  have v := (f ⟨i.val+(m-1-i.val),by omega⟩).isLt
  omega

theorem gap_mono (f : Fin m ↪o Fin n) {i j : Fin m} (h : i ≤ j) :
    (f i).val - i.val ≤ (f j).val - j.val := by
  have u : (f i).val+(j.val-i.val) ≤ (f ⟨i.val+(j.val-i.val),by omega⟩).val :=
    growth f i.val (j.val-i.val) (by omega)
  have hj : (⟨i.val+(j.val-i.val),by omega⟩ : Fin m) = j := Fin.ext (by simp [h])
  rw [hj] at u
  omega

def offset (L : ℕ) (f : Fin m ↪o Fin n) (i : Fin m) :=
  i.val + ((f i).val - i.val) / L

theorem offset_inc (L : ℕ) (f : Fin m ↪o Fin n) : StrictMono (offset L f) := by
  intro i j h
  unfold offset
  exact Nat.add_lt_add_of_lt_of_le (Fin.lt_def.mp h) (Nat.div_le_div_right (gap_mono f h.le))

def code (L : ℕ) (f : Fin m ↪o Fin n) := univ.image (offset L f)

theorem code_valid (L : ℕ) (f : Fin m ↪o Fin n) :
    code L f ∈ powersetCard m (range (m + (n-m)/L)) := by
  refine mem_powersetCard.mpr ⟨?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.add_lt_add_of_lt_of_le i.isLt
      (Nat.div_le_div_right (allowance f i)))
  · rw [code,card_image_of_injective _ (offset_inc L f).injective,card_univ,Fintype.card_fin]

theorem code_close {L : ℕ} (hL : 0 < L) {f g : Fin m ↪o Fin n} (h : code L f = code L g)
    (i : Fin m) : Nat.dist (f i).val (g i).val < L := by
  have s := (mem_powersetCard.mp (code_valid L f)).2
  have u : offset L f = (code L f).orderEmbOfFin s :=
    orderEmbOfFin_unique _ (fun j => mem_image.mpr ⟨j,mem_univ _,rfl⟩) (offset_inc L f)
  have v : offset L g = (code L f).orderEmbOfFin s := orderEmbOfFin_unique _
    (fun j => by rw [h];exact mem_image.mpr ⟨j,mem_univ _,rfl⟩) (offset_inc L g)
  have e := congrFun (u.trans v.symm) i
  unfold offset at e
  have d := Nat.add_left_cancel e
  have a := Nat.mod_add_div ((f i).val - i.val) L
  have b := Nat.mod_add_div ((g i).val - i.val) L
  rw [d] at a
  have r := Nat.mod_lt ((f i).val - i.val) hL
  have t := Nat.mod_lt ((g i).val - i.val) hL
  have p := baseline f i
  have q := baseline g i
  unfold Nat.dist
  omega

/-- Every embedding of one prescribed pattern determines a sorted position
list f, a sorted value list g, and the common rank function sigma. The value
labeling y may have repeated values outside the embeddings. For an actual
permutation y is injective. -/
theorem count_embeddings {L : ℕ} (hL : 0 < L)
    (y : Fin n → Fin n) (E : Finset (Fin n))
    (exc : ∀ i j, Nat.dist i.val j.val < L → Nat.dist (y i).val (y j).val < L →
      i ≠ j → i ∈ E)
    (sigma : Fin m → Fin m)
    (W : Finset (Fin m ↪o Fin n))
    (shape : ∀ f ∈ W, ∃ g : Fin m ↪o Fin n, ∀ i, y (f i) = g (sigma i)) :
    W.card ≤ 2^E.card * ((m + (n-m)/L).choose m * (m + (n-m)/L).choose m) := by
  have witness (z : W) := shape z.val z.property
  choose G act using witness
  let T := powersetCard m (range (m + (n-m)/L))
  let b (z : W) := E ∩ (univ.image z.val)
  let data (z : W) := (b z,code L z.val,code L (G z))
  have h : W.attach.card ≤ (E.powerset ×ˢ T ×ˢ T).card := by
    refine card_le_card_of_injOn data ?_ ?_
    · intro z _
      exact mem_product.mpr ⟨mem_powerset.mpr inter_subset_left,
        mem_product.mpr ⟨code_valid L z.val,code_valid L (G z)⟩⟩
    · intro a _ d _ eq
      change (b a,code L a.val,code L (G a)) = (b d,code L d.val,code L (G d)) at eq
      simp only [Prod.mk.injEq] at eq
      obtain ⟨eb,ex,ey⟩ := eq
      have hx (i) : a.val i ∈ univ.image d.val := by
        by_cases he : a.val i = d.val i
        · exact mem_image.mpr ⟨i,mem_univ _,he.symm⟩
        have hy := code_close hL ey (sigma i)
        rw [← act a i,← act d i] at hy
        have hm : a.val i ∈ b a := mem_inter.mpr
          ⟨exc _ _ (code_close hL ex i) hy he,mem_image.mpr ⟨i,mem_univ _,rfl⟩⟩
        rw [eb] at hm
        exact (mem_inter.mp hm).2
      have s : (univ.image d.val).card = m := by
        rw [card_image_of_injective _ d.val.injective,card_univ,Fintype.card_fin]
      have hd : d.val = (univ.image d.val).orderEmbOfFin s :=
        orderEmbOfFin_unique' _ (fun i => mem_image.mpr ⟨i,mem_univ _,rfl⟩)
      exact Subtype.ext ((orderEmbOfFin_unique' s hx).trans hd.symm)
  simpa [T] using h

end DeletionEncoding

#print axioms DeletionEncoding.growth
#print axioms DeletionEncoding.baseline
#print axioms DeletionEncoding.allowance
#print axioms DeletionEncoding.gap_mono
#print axioms DeletionEncoding.offset_inc
#print axioms DeletionEncoding.code_valid
#print axioms DeletionEncoding.code_close
#print axioms DeletionEncoding.count_embeddings
