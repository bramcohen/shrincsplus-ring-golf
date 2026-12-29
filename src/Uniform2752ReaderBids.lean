import Uniform2752ReaderTerminals
import Uniform2752ReaderProposal

/-! The physical table of bids for first nonseed unframed reads.
An absent target suppresses only the mark. Input activity gates only
the middle, deep, and quarter fees. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open Uniform2754.Menu (Answer)
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000

theorem FitsRow.raise {j k : Fin 14} {p : Answer → Prop}
    (h : FitsRow j p) (e : physicalCap j ≤ physicalCap k) : FitsRow k p :=
  le_trans h (mul_le_mul_of_nonneg_left e (by positivity))

structure DrawTarget where
  rank : ℕ
  carry : ℕ
  ct : ℕ
  nx : ℕ

inductive Action where
  | skip
  | middle (live : Bool) (target : Option ℕ)
  | ordinary (live : Bool) (target : Option ℕ)
  | owner (target : Option ℕ)
  | join (target : Option ℕ)
  | judge (target : Option DrawTarget)
  | guard (live : Bool) (target : Option ℕ)
  | belowGuard (live : Bool) (target : Option ℕ)
  | chain (target : Option ℕ)
  | start (target : Option ℕ)
  | save
  | doubleTip (target : Option ℕ)
  | key (pk : ℕ)

namespace Action

def projected (n d : ℕ) (target : Option ℕ) (w : Answer) : Prop :=
  target = some (projection n d w)

def draw (target : Option DrawTarget) (w : Answer) : Prop :=
  match target with
  | none => False
  | some x => judgeMark x.rank x.carry x.ct x.nx w

def bid : Action → Bid
  | .skip => silentBid 0
  | .middle l y => ⟨1, l, projected 121 131 y⟩
  | .ordinary l y => ⟨2, l, projected 121 131 y⟩
  | .owner y => ⟨3, true, projected 120 131 y⟩
  | .join y => ⟨4, true, projected 120 131 y⟩
  | .judge y => ⟨5, true, draw y⟩
  | .guard l y => ⟨7, l, projected 121 135 y⟩
  | .belowGuard l y => ⟨8, l, projected 121 131 y⟩
  | .chain y => ⟨9, true, projected 121 131 y⟩
  | .start y => ⟨10, true, projected 121 131 y⟩
  | .save => silentBid 11
  | .doubleTip y => ⟨12, true, projected 119 131 y⟩
  | .key pk => ⟨13, true, keyMark pk⟩

private theorem projected_fits {n d : ℕ} {j : Fin 14}
    (h : ∀ y, FitsRow j (fun w => projection n d w = y)) (t : Option ℕ) :
    FitsRow j (projected n d t) := by
  cases t with
  | none => exact (FitsRow.empty j).subset (by simp [projected])
  | some y => exact (h y).subset fun _ e => (Option.some.inj e).symm

theorem fits (a : Action) : FitsRow a.bid.row a.bid.target := by
  cases a with
  | skip => exact FitsRow.empty 0
  | middle _ y => exact (projected_fits ordinary_fits y).raise (k := 1) (by decide +kernel)
  | ordinary _ y => exact projected_fits ordinary_fits y
  | owner y => exact projected_fits owner_fits y
  | join y => exact (projected_fits owner_fits y).raise (k := 4) (by decide +kernel)
  | judge y =>
    cases y with
    | none => exact FitsRow.empty 5
    | some x => exact judge_fits x.rank x.carry x.ct x.nx
  | guard _ y => exact projected_fits guardWord_fits y
  | belowGuard _ y => exact (projected_fits ordinary_fits y).raise (k := 8) (by decide +kernel)
  | chain y => exact (projected_fits ordinary_fits y).raise (k := 9) (by decide +kernel)
  | start y => exact (projected_fits ordinary_fits y).raise (k := 10) (by decide +kernel)
  | save => exact FitsRow.empty 11
  | doubleTip y => exact projected_fits doubleTip_fits y
  | key pk => exact key_fits pk

theorem guarded_mark (a : Action) : (guarded a.bid).mark = a.bid.target :=
  a.bid.guard a.fits

end Action
end
end Uniform2754.Compiler.Tape.ReaderService
