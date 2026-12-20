import Uniform2754IncompleteWaveResidual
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
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteLaw (spec28 spec32)
open _root_.Uniform2754.IncompleteRows (Roots Row)
namespace Itinerary
variable {R : Roots} {k : Fin 3} {B : ℕ}

theorem bridgeBits (ok : Terminal.Rates R) (small : n ≤ 28) (stop : B ≤ 32)
    (bridge : BridgeBound k n B) : BitBound R k n B := by
  intro i bs A h
  have eq : i.bitFee R B = i.pathFee B * i.terminalBits R := (mul_assoc ..).symm
  rw [eq]
  rcases A.eq_empty_or_nonempty with empty|⟨e,he⟩
  · rw [empty,sum_empty]
    exact mul_nonneg (i.pathNN B) (mul_nonneg (wordBitsNN ..)
      (mul_nonneg (rowFeeNN ..) (mul_nonneg (wordBitsNN ..)
        (mul_nonneg (rowFeeNN ..) (tailNN ..)))))
  obtain ⟨r,b,m,_⟩ := (h e he).1
  change i.matched k B r b at m
  have a := avgMono (residualLe (bs:=bs) R small stop bridge m A (fun p hp => (h p hp).2))
  rw [avgOver,avgTimes] at a
  simp only [avgTimes] at a
  exact a.trans (mul_le_mul_of_nonneg_left (endMean ok small m _) (pathNN i B))

theorem paysBridge (A : Row t) (branch : B = 28 ∨ B = 32) (small : n ≤ 28)
    (mono : ∀ r, Monotone (A.roots.up r)) (c : Checks A.roots)
    (ok : Terminal.Rates A.roots) (check : SeedChecks)
    (mid : Matches spec28 midCode) (lastOk : Matches spec32 lastCode)
    (bridge : BridgeBound k n B) : PaysCut A k n B :=
  paysBits A branch small mono c ok check mid lastOk (bridgeBits ok small (by omega) bridge)

#print axioms paysBridge
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
