import Uniform2754IncompleteTerminalWordStage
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
open _root_.Uniform2754.IncompleteEndFold (wordKernel)
variable {R : Roots} {B a : ℕ} {rho : ℕ → ℚ≥0} {X : Type}

structure Entry (n : ℕ) where
  runs : Fin n → Choice
  shape : Shape n
  arrivals : Finset (Fin n)
  repairs : Finset (Fin n)
  mask : ℕ

namespace Entry
variable (e : Entry n)

def valid (B : ℕ) (bs : List Bool) (w : ℕ) (paid : Bool) (K S U : Finset (Fin n)) :=
  WordData B bs w paid K S U e.runs e.shape e.arrivals e.repairs e.mask

def agrees (z : Entry n) :=
  e.arrivals = z.arrivals ∧ e.repairs = z.repairs ∧ e.runs = z.runs ∧
    rolesAt e.repairs e.shape = rolesAt e.repairs z.shape

def remaining (S : Finset (Fin n)) := (S \ e.arrivals) \ e.repairs

def next (K : Finset (Fin n)) := liveSet (K ∪ e.arrivals) e.runs

def bill (p : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (K U : Finset (Fin n)) (g : ℚ) :=
  runBill p b K e.arrivals U e.runs * (rowFee p e.repairs U e.shape * g)

theorem billNN (p : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (K U : Finset (Fin n)) {g : ℚ}
    (h : 0 ≤ g) : 0 ≤ e.bill p b K U g :=
  mul_nonneg (runBillNN ..) (mul_nonneg (rowFeeNN ..) h)

end Entry

def tailBill (F : FoldState → ℚ≥0) (K S U : Finset (Fin n)) :=
  factor S.card (S ∩ U).card * (F (endState K S U) : ℚ)

theorem tailNN (F : FoldState → ℚ≥0) (K S U : Finset (Fin n)) :
    0 ≤ tailBill F K S U := mul_nonneg (factorNN ..) (by positivity)

theorem finalWord (ok : Rates R) (ha : a ≤ 8) (lo : 36 ≤ B) (hw : B ≤ 40)
    (cost : Enough rho) (bs : List Bool) (K S U : Finset (Fin n)) (small : n ≤ 28)
    (dis : Disjoint K S) (hr : U.Nonempty → 2 ≤ U.card ∧ U.card ≤ 28)
    (A : Finset X) (E : X → Entry n) (F : FoldState → ℚ≥0)
    (data : ∀ t ∈ A, (E t).valid B bs 40 false K S U)
    (inj : ∀ t ∈ A, ∀ z ∈ A, (E t).agrees (E z) → t = z) :
    let p := rates R a U.card 0
    ∑ t ∈ A, (E t).bill p (40-B) K U
      (tailBill F ((E t).next K) ((E t).remaining S) U) ≤
      tailBill (wordKernel (block rho p (40-B) true false) F) K S U := by
  intro p
  apply wordStage ok ha lo hw (by decide) cost bs false true K S U small dis hr A
    (fun t => (E t).runs) (fun t => (E t).shape) (fun t => (E t).arrivals)
    (fun t => (E t).repairs) (fun t => (E t).mask) data F
    (fun t => tailBill F ((E t).next K) ((E t).remaining S) U) (fun _ _ => tailNN ..)
  intro D sub v h y fixed eq
  rcases D.eq_empty_or_nonempty with rfl | ⟨t,ht⟩
  · rw [sum_empty]
    exact tailNN F _ _ _
  have one : D = {t} := by
    apply eq_singleton_iff_unique_mem.mpr
    refine ⟨ht,fun z hz => inj z (sub hz) t (sub ht) ?_⟩
    obtain ⟨l,m,r⟩ := fixed t ht
    obtain ⟨l',m',r'⟩ := fixed z hz
    exact ⟨l'.trans l.symm,m'.trans m.symm,r'.trans r.symm,by rw [m']; exact eq z hz t ht⟩
  obtain ⟨l,m,r⟩ := fixed t ht
  rw [one,sum_singleton,Entry.next,Entry.remaining,l,m,r]
  exact le_rfl

#print axioms finalWord
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
