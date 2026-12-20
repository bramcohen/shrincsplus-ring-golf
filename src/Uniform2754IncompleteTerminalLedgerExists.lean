import Uniform2754IncompleteTerminalLedgerCover
import Uniform2754IncompleteTerminalBill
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
variable {m l : MaskRow s} {e : Shape n} {z : EndRow s}

theorem ledgerExists (p : ℕ → ℚ≥0 × ℚ≥0) (U : Finset (Fin n))
    (branch : B = 36 ∨ B = 40) (small : n ≤ 28) (h : realizes k B s e m l z) :
    ∃ bs ∈ words (44-B), ∃ c : Ledger n, (c.Valid B bs s U ∧ c.GuardOK B s) ∧
      c.covers p B bs s U m l z e := by
  obtain ⟨r,b,ok,eq,cs,off,first,last,zt,zh⟩ := h
  obtain ⟨L⟩ := build ok.1
  have contacts (i) (hi : i ∈ s) := cs ⟨i,hi⟩
  have lo : 36 ≤ B := by omega
  have hi : B ≤ 44 := by omega
  obtain ⟨d,hd,T,ht,inc,w,hw,g,all,freshEq⟩ := attachGuard lo hi ok eq cs zt zh
  have sub := (mem_powersetCard.mp ht).1
  obtain ⟨y,N,ten⟩ := wordWitness (k:=k) (w:=10) (B:=B) (b:=b) (r:=r)
    (by omega) (by decide) last
  have len := (readBitsOk r B (44-B)).1
  refine ⟨readBits r B (44-B),wordsMem len,?_⟩
  rcases branch with rfl|rfl
  · obtain ⟨x,M,a⟩ := wordWitness (k:=k) (w:=9) (B:=36) (b:=b) (r:=r)
      (by decide) (by decide) (first rfl)
    obtain ⟨val,guard,ma,la,surv,f⟩ := build36 L small ok eq contacts a ten U
    rw [eq,splitTarget hi] at val
    refine ⟨from36 L x y M N e,⟨val.prefix (.inl rfl) len,guard⟩,ma,la,?_⟩
    rw [surv,f]
    exact ⟨d,hd,T,ht,inc,w,hw,all,fit36 L ok eq contacts off a ten f sub g freshEq p U⟩
  obtain ⟨val,guard,ma,la,surv,f⟩ := build40 L small ok eq contacts ten U m
  rw [eq,splitTarget hi] at val
  refine ⟨from40 L y N e,⟨val.prefix (.inr rfl) len,guard⟩,ma,la,?_⟩
  rw [surv,f]
  exact ⟨d,hd,T,ht,inc,w,hw,all,fit40 L ok eq contacts off ten f sub g freshEq p U⟩

#print axioms ledgerExists
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
