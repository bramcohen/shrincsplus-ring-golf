import Uniform2752ReaderLog

/-! The split sign image identifies the two submission constants.
Only the presentation of the win event changes. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open _root_.Alias29.U2752
open OracleComp OracleSpec OracleComp.EvalDist
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000

theorem logWin_eq_win (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ) :
    logWin a Q = win a Q := by
  have event : (fun t : Bool × ℕ => t.1 = true ∧ t.2 ≤ Q) =
      (fun (won, calls) => won = true ∧ calls ≤ Q) := by
    funext t
    cases t
    rfl
  unfold logWin
  rw [event] <;> rfl

def LogReader.toReader2752 {a : ShrincsGolf.Adversary images2752.sizes}
    {Q : ℕ} (r : LogReader a Q) : Reader2752 a Q where
  Dm := r.Dm
  hDm := r.hDm
  Ut := r.Ut
  Us := r.Us
  Ub := r.Ub
  Uo := r.Uo
  ft := r.ft
  fs := r.fs
  fb := r.fb
  fo := r.fo
  rows := r.rows
  Msg := r.Msg
  C := r.C
  fMsg := r.fMsg
  dMsg := r.dMsg
  fC := r.fC
  coin := r.coin
  v := r.v
  adv := r.adv
  amount := r.amount
  cmp := r.cmp
  top := (logWin_eq_win a Q).symm.le.trans r.top

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
