import Uniform2754IncompleteTerminalLedgerExists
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
set_option synthInstance.maxHeartbeats 180000
variable {B : ℕ} {s U : Finset (Fin n)} {k : Fin 3}

structure LedgerCover (p : ℕ → ℚ≥0 × ℚ≥0) (k : Fin 3) (B : ℕ) (s U : Finset (Fin n))
    (A : List Bool → Finset (Ledger n)) : Prop where
  valid : ∀ bs, ∀ c ∈ A bs, c.Valid B bs s U ∧ c.GuardOK B s
  cover : ∀ m l z, ∀ e ∈ inventory B s, realizes k B s e m l z →
    ∃ bs ∈ words (44-B), ∃ c ∈ A bs, c.covers p B bs s U m l z e

theorem finiteCover (p : ℕ → ℚ≥0 × ℚ≥0) (k : Fin 3) (s U : Finset (Fin n))
    (branch : B = 36 ∨ B = 40) (small : n ≤ 28) :
    ∃ A, LedgerCover p k B s U A := by
  let _ : DecidableEq (Ledger n) := Classical.typeDecidableEq _
  let D := (univ : Finset (MaskRow s × MaskRow s × EndRow s)) ×ˢ inventory B s
  let W := D.filter fun z => realizes k B s z.2 z.1.1 z.1.2.1 z.1.2.2
  have witness (v : W) := ledgerExists p U branch small (mem_filter.mp v.property).2
  have pick : ∀ v : W, ∃ q : List Bool × Ledger n, q.1 ∈ words (44-B) ∧
      (q.2.Valid B q.1 s U ∧ q.2.GuardOK B s) ∧
      q.2.covers p B q.1 s U v.val.1.1 v.val.1.2.1 v.val.1.2.2 v.val.2 := by
    intro v
    obtain ⟨bs,h,c,g,f⟩ := witness v
    exact ⟨(bs,c),h,g,f⟩
  choose q hq using pick
  let A := fun bs => (univ.image fun v : W => (q v).2).filter fun c =>
    c.Valid B bs s U ∧ c.GuardOK B s
  refine ⟨A,fun _ _ hc => (mem_filter.mp hc).2,?_⟩
  intro m l z e he hr
  let v : W := ⟨((m,l,z),e),mem_filter.mpr ⟨mem_product.mpr ⟨mem_univ _,he⟩,hr⟩⟩
  exact ⟨(q v).1,(hq v).1,(q v).2,mem_filter.mpr
    ⟨mem_image_of_mem _ (mem_univ v),(hq v).2.1⟩,(hq v).2.2⟩

#print axioms finiteCover
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
