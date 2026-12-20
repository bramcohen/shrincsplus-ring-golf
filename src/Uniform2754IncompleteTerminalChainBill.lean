import Uniform2754IncompleteTerminalFinalWord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteRows (Roots)
open _root_.Uniform2754.IncompleteEndFold (wordKernel payKernel)
variable {R : Roots} {a : ℕ} {rho : ℕ → ℚ≥0} {X : Type}

def lastBill (p : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (F : FoldState → ℚ≥0)
    (K S U : Finset (Fin n)) (y : Entry n) :=
  y.bill p b K U (tailBill F (y.next K) (y.remaining S) U)

theorem lastNN (p : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (F : FoldState → ℚ≥0)
    (K S U : Finset (Fin n)) (y : Entry n) : 0 ≤ lastBill p b F K S U y :=
  y.billNN _ _ _ _ (tailNN ..)

theorem chainBillFrom (ok : Rates R) (ha : a ≤ 8) (cost : Enough rho)
    (bs : List Bool) (paid : Bool) (C S U : Finset (Fin n)) (small : n ≤ 28) (sep : Disjoint C S)
    (hr : U.Nonempty → 2 ≤ U.card ∧ U.card ≤ 28)
    (A : Finset X) (x y : X → Entry n) (F : FoldState → ℚ≥0)
    (one : ∀ t ∈ A, (x t).valid 36 bs 36 paid C S U)
    (two : ∀ t ∈ A, (y t).valid 36 bs 40 false ((x t).next C) ((x t).remaining S) U)
    (inj : ∀ t ∈ A, ∀ z ∈ A, (x t).agrees (x z) → (y t).agrees (y z) → t = z) :
    let p := rates R a U.card 0
    ∑ t ∈ A, (x t).bill p 0 C U
      (lastBill p 4 F ((x t).next C) ((x t).remaining S) U (y t)) ≤
      tailBill (wordKernel (block rho p 0 false paid)
        (wordKernel (block rho p 4 true false) F)) C S U := by
  intro p
  apply wordStage ok ha le_rfl le_rfl (by decide) cost bs paid false C S U small
    sep hr A (fun t => (x t).runs) (fun t => (x t).shape)
    (fun t => (x t).arrivals) (fun t => (x t).repairs) (fun t => (x t).mask) one
    (wordKernel (block rho p 4 true false) F)
    (fun t => lastBill p 4 F ((x t).next C) ((x t).remaining S) U (y t))
    (fun _ _ => lastNN ..)
  intro D sub v h r fixed eq
  let K := liveSet (C ∪ v) r
  let L := (S \ v) \ h
  have dis : Disjoint K L := by
    have cut : Disjoint (C ∪ v) (S \ v) :=
      disjoint_union_left.mpr ⟨sep.mono_right sdiff_subset,disjoint_sdiff⟩
    exact (cut.mono_left (filter_subset _ _)).mono_right sdiff_subset
  have same (t) (ht : t ∈ D) : (x t).next C = K ∧ (x t).remaining S = L := by
    obtain ⟨u,l,z⟩ := fixed t ht
    simp only [Entry.next,Entry.remaining,u,l,z,K,L,and_self]
  have data (t) (ht : t ∈ D) : (y t).valid 36 bs 40 false K L U := by
    rw [←(same t ht).1,←(same t ht).2]
    exact two t (sub ht)
  have unique : ∀ t ∈ D, ∀ z ∈ D, (y t).agrees (y z) → t = z := by
    intro t ht z hz
    apply inj t (sub ht) z (sub hz)
    obtain ⟨b,c,e⟩ := fixed t ht
    obtain ⟨b',c',e'⟩ := fixed z hz
    exact ⟨b.trans b'.symm,c.trans c'.symm,e.trans e'.symm,by rw [c];exact eq t ht z hz⟩
  refine le_trans ?_ (finalWord ok ha le_rfl (by decide) cost bs K L U small dis hr D y F data unique)
  apply sum_le_sum
  intro t ht
  rw [(same t ht).1,(same t ht).2]
  exact le_rfl

theorem chainBill36 (ok : Rates R) (ha : a ≤ 8) (cost : Enough rho)
    (bs : List Bool) (S U : Finset (Fin n)) (small : n ≤ 28)
    (hr : U.Nonempty → 2 ≤ U.card ∧ U.card ≤ 28)
    (A : Finset X) (x y : X → Entry n) (F : FoldState → ℚ≥0)
    (one : ∀ t ∈ A, (x t).valid 36 bs 36 true ∅ S U)
    (two : ∀ t ∈ A, (y t).valid 36 bs 40 false ((x t).next ∅) ((x t).remaining S) U)
    (inj : ∀ t ∈ A, ∀ z ∈ A, (x t).agrees (x z) → (y t).agrees (y z) → t = z) :
    let p := rates R a U.card 0
    ∑ t ∈ A, (x t).bill p 0 ∅ U
      (lastBill p 4 F ((x t).next ∅) ((x t).remaining S) U (y t)) ≤
      tailBill (wordKernel (block rho p 0 false true)
        (wordKernel (block rho p 4 true false) F)) ∅ S U := by
  exact chainBillFrom ok ha cost bs true ∅ S U small (by simp) hr A x y F one two inj

#print axioms chainBillFrom
#print axioms chainBill36
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
