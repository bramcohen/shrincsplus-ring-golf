import Uniform2754PairedHighCaps
import Uniform2754PairedHighStage
import Uniform2754PairedHighQ30Entry
import Uniform2754PairedHighQ34Entry
import Uniform2754PairedHighQ44Entry
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps
open Contacts Paired Paired.RapidRank _root_.Alias29.PairLite _root_.Alias29.PairLite.Tape.P2Kernel.Tile
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 42000
def FirstRow (k : Fin 3) (q : ℕ) (B : Tape.Rates) :=
 ∀ n, n ≤ q → ∀ f, f ≤ 1 →
   Tape.charge registered (Event.width k) 0 B false false f n 0 0 0 0 ≤ (startsAt k.val q).getD n 0
theorem firstBound {k : Fin 3} {q : ℕ} {B : Tape.Rates}
  (h : (List.range (q+1)).all (fun n => (List.range 2).all (fun f =>
    decide (Tape.sharing registered (Event.width k) 0 (Tape.memo B) false false f n 0 0 0 0 ≤
    (startsAt k.val q).getD n 0))) = true) : FirstRow k q B := by
 intro n hn f hf
 have a := List.all_eq_true.mp h n (List.mem_range.mpr (by omega))
 have e := of_decide_eq_true (List.all_eq_true.mp a f (List.mem_range.mpr (by omega)))
 rw [sharingEq registered registered_ok,Tape.memoEq] at e
 exact e
def Flight (u q : ℕ) (X : Tape.Rates) :=
 ∃ B, CommonSlices u q (if q < 44 then 8 else 10) B ∧ B 1 = X
theorem first30u16 : FirstRow 0 30 Q30B1U16.output := firstBound Q30Entry.ok16
theorem first30u32 : FirstRow 1 30 Q30B1U32.output := firstBound Q30Entry.ok32
theorem first34u16 : FirstRow 0 34 Q34B1U16.output := firstBound Q34Entry.ok16
theorem first34u32 : FirstRow 1 34 Q34B1U32.output := firstBound Q34Entry.ok32
theorem first34u64 : FirstRow 2 34 Q34B1U64.output := firstBound Q34Entry.ok64
theorem first44u16 : FirstRow 0 44 Q44B1U16.output := firstBound Q44Entry.ok16
theorem first44u32 : FirstRow 1 44 Q44B1U32.output := firstBound Q44Entry.ok32
theorem first44u64 : FirstRow 2 44 Q44B1U64.output := firstBound Q44Entry.ok64
theorem flightRow {k : Fin 3} {q : ℕ} {X : Tape.Rates}
  (p : FirstRow k q X) (h : Flight (Event.width k) q X) :
  ∃ B, CommonSlices (Event.width k) q (if q < 44 then 8 else 10) B ∧ FirstRow k q (B 1) := by
 obtain ⟨B,hb,e⟩ := h
 exact ⟨B,hb,e.symm ▸ p⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedHigh.Caps
