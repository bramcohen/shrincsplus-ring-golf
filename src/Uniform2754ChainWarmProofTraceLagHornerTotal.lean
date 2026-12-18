import Uniform2754ChainWarmProofTraceLagHornerSum
import Uniform2754ChainWarmProofTraceLagHornerSubset
namespace WarmCore.Intake.Light.Lag.Horner
open Finset Polynomial Uniform2754.Small.Packed
set_option maxHeartbeats 850000
set_option maxRecDepth 5000
variable {R : Type} [CommSemiring R]

def column (q L : ℕ) (rich : Bool) (x : R) (k y t h : ℕ) (z : Point × ℕ) :=
  columnG q L rich x (q-k-z.1.i) t z *
    (if z.1.F=0 then arrive (y+2*x) z.1.i h else hit (y+2*x) (y+4*x) (z.1.i-z.1.F) h)

theorem entryG_mem (k i F n : ℕ) (V : Lines) (z : Point × ℕ)
    (hz : z ∈ entriesG k i F n V) : z.1.i=i ∧ z.1.F=F := by
  apply List.mem_flatMap.mp at hz
  obtain ⟨g,_,hx⟩ := hz
  rcases List.mem_append.mp hx with h|h
  · obtain ⟨hi,_,hf,_⟩ := entryC_mem _ _ _ _ _ _ _ _ h
    exact ⟨hi,hf⟩
  · split at h
    · obtain ⟨hi,_,hf,_⟩ := entryC_mem _ _ _ _ _ _ _ _ h
      exact ⟨hi,hf⟩
    · contradiction

theorem entryGH_sum (q L k i F : ℕ) (rich : Bool) (x : R) (y t h : ℕ) (V : Lines) :
    ((entriesG k i F (q-k-i) V).map (column q L rich x k y t h)).sum =
      gsum q L rich (q-k-i) t x V *
        (if F=0 then arrive (y+2*x) i h else hit (y+2*x) (y+4*x) (i-F) h) := by
  rw [←entryG_sum _ _ k i F,←mul_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  obtain ⟨hi,hF⟩ := entryG_mem _ _ _ _ _ _ hz
  rw [column,hi,hF]

theorem column_sum (q L k : ℕ) (rich : Bool) (x : R) (y t h : ℕ) (D : Deck) :
    ((entries q k D).map (column q L rich x k y t h)).sum =
      hsum q L rich y (q-k) t h x D := by
  rw [entries,sum_range_flat,hsum_ribbon,expand_coeff,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [List.map_append,List.sum_append,entryGH_sum,show q-k-i.val-1=q-k-(i.val+1) by omega,
    entryGH_sum]
  simp only [hleft,hright,if_true,Nat.one_ne_zero,if_false,List.getD,
    List.getElem?_eq_getElem i.isLt,Option.getD_some,Nat.add_sub_cancel,
    show q-k-(i.val+1)=q-k-i.val-1 by omega]

theorem coefficient_sum (D : List (Point × ℕ)) (f : Point × ℕ → ℕ[X]) (i : ℕ) :
    (D.map (fun z => (f z).coeff i)).sum = (D.map f).sum.coeff i := by
  induction D <;> simp_all

theorem source_bound {q L k y t h p b e : ℕ} {rich : Bool} {D : Deck} {Z : Rows}
    (ok : Certifies q L rich y (q-k) D Z) (hp : p≤q) (hb : b≤e) (he : e+(t+h)≤L) :
    ((cohort q k (restore D)).map (fun z =>
      (column q L rich (X : ℕ[X]) k y t h z).coeff (address q L p b e))).sum ≤
      limb radix (row Z t h) (address q L p b e) := by
  apply le_trans (entries_upper q k D _)
  rw [coefficient_sum,column_sum,ok t h p b e hp hb he]

#print axioms source_bound
