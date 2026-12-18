import Uniform2754HighSourceRoot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch PhysicalRanks
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
variable (k : Fin 3)


def offHits (t : ℕ) (s : Site) (o : Fin (Event.width k)) :=
  (hits k t s).filter (fun x => x.1≠o)
def reducedIndex (o : Fin (Event.width k)) (t : ℕ) (x : Core k) :=
  if o.val < x.1.val then initialIndex k t x - 2049*(2^t/2049)
  else initialIndex k t x

theorem compressed (o : Fin (Event.width k)) (t : ℕ) (x : Core k) (ne : x.1≠o) :
    reducedIndex k o t x + 2049*(2^t/2049) < Event.width k * 2^t ∧
    reducedIndex k o t x % 2049 = initialIndex k t x % 2049 ∧
    (o.val < x.1.val ↔ o.val*2^t ≤ reducedIndex k o t x) := by
  have z := initialLimit k t x
  unfold reducedIndex
  split
  · rename_i a
    have u := Nat.mul_le_mul_right (2^t) a
    rw [Nat.succ_mul] at u
    have v : x.1.val * 2^t ≤ initialIndex k t x := Nat.le_add_right _ _
    omega
  rename_i a
  have b : x.1.val<o.val := by omega
  have q : initialIndex k t x < o.val*2^t := flatten_lt b _
  have u := Nat.mul_le_mul_right (2^t) o.isLt
  rw [Nat.succ_mul] at u
  omega

theorem offCount {t : ℕ} (ht : t≤44) (s : Site) (o : Fin (Event.width k)) :
    (offHits k t s o).card * (Event.width k * 2^t) ≤
    Fintype.card (Core k) * ((Event.width k * 2^t +2048)/2049 - 2^t/2049) := by
  let V := (Event.width k * 2^t+2048)/2049-2^t/2049
  let D := Fin (Event.width k) × Bits t
  have card : (univ : Finset D).card = Event.width k * 2^t := by simp [D]
  change _ ≤ Fintype.card (Core k) * V
  rw [←card_univ (α:=Core k),←card_range V,←card_product,←card,←card_product]
  apply card_le_card_of_injOn (fun z => (fillRoot k z.1 z.2,reducedIndex k o t z.1/2049))
  · intro z hz
    refine mem_product.mpr ⟨mem_univ _,mem_range.mpr ?_⟩
    have l := (compressed k o t z.1 (mem_filter.mp (mem_product.mp hz).1).2).1
    dsimp only [V]; omega
  intro x hx y hy eq
  have q : reducedIndex k o t x.1/2049=reducedIndex k o t y.1/2049 :=
    congrArg (fun z => z.2) eq
  obtain ⟨xhit,xn⟩ := mem_filter.mp (mem_product.mp hx).1
  obtain ⟨yhit,yn⟩ := mem_filter.mp (mem_product.mp hy).1
  have pos := congrArg Fin.val (((mem_filter.mp xhit).2).trans ((mem_filter.mp yhit).2).symm)
  rw [initialPosition,initialPosition] at pos
  obtain ⟨_,a1,b1⟩ := compressed k o t x.1 xn
  obtain ⟨_,a2,b2⟩ := compressed k o t y.1 yn
  have e : reducedIndex k o t x.1=reducedIndex k o t y.1 := by omega
  have same : initialIndex k t x.1=initialIndex k t y.1 := by
    have keep (w : Core k) (h : o.val<w.1.val) : 2049*(2^t/2049) ≤ initialIndex k t w := by
      have z := Nat.mul_le_mul_right (2^t) h
      rw [Nat.succ_mul] at z
      unfold initialIndex
      omega
    by_cases h : o.val<x.1.1.val
    · have j := b2.mpr (e ▸ b1.mp h)
      have k1 := keep _ h
      have k2 := keep _ j
      simp only [reducedIndex,if_pos h,if_pos j] at e
      omega
    have j : ¬o.val<y.1.1.val := fun w => h (b1.mpr (e.symm ▸ b2.mp w))
    simpa only [reducedIndex,if_neg h,if_neg j] using e
  obtain ⟨a,bits⟩ := initialUnique k t x.1 y.1 same
  have d : Window.patch k 0 x.1 x.2.2=Window.patch k 0 y.1 y.2.2 := by
    have e := congrArg (fun z => z.1.2) eq
    exact Prod.ext a e
  refine Prod.ext (Prod.ext a ?_) (Prod.ext (congrArg (fun z => z.1.1) eq) ?_)
  · funext i
    by_cases h : i.val<t
    · have z := congrFun bits ⟨i.val,h⟩
      simpa only [read,zero_add,routeOf,dif_pos i.isLt] using z
    have z := congrFun (congrArg Prod.snd d) i
    simpa only [Window.patch,zero_add,h,and_false,dif_neg,not_false_eq_true] using z
  rw [←Window.patchBits k (a:=0) (by omega : 0+t≤44) x.1 x.2.2,
      ←Window.patchBits k (a:=0) (by omega : 0+t≤44) y.1 y.2.2,d]

#print axioms offCount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
