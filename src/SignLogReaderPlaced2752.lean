import SignLogReaderReplay2752
import SignLogReaderSite2752

/-! The selector law is needed only on the installed option.
See SignLogReaderJoint2752, one placed sign. -/
namespace Alias29.U2752.SignerLog.Reader.CapReplay
open ShrincsGolf OracleComp OracleSpec
open Alias29.Contest Alias29.Contest.SaltWire
open Uniform2752.Digest (Mark Place pick)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.PhysSelect (addrEq)
open Short2755.Primary.RootGame.Alias29.External.Projection
  (msg Dig Starts DigTab FibTab)
open _root_.Alias29.Digest (Answer)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000
attribute [local irreducible] msg

def decoded (mark : Mark) (keep : Place → Bool) (answer : BitVec 256 → Answer)
    (y : BitVec 256) : Option Answer :=
  (pick mark y).bind fun p => if keep p then some (answer y) else none

variable {Out : Type} {mark : Mark}
  {visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
  {m : Message} {base : Salt} {h : Hash} {fs : History Place}
  {keep : Place → Bool} {i j : Nat} {p : Place} {out : Out}
  {d : Dig} {r : Starts} {H : DigTab}

theorem Success.installed (a : Success mark visit m base h out i j fs p)
    (span : 2^25 ≤ d.T) (kept : keep p = true)
    (off : ∀ f ∈ fs, ∀ q, addrEq f.2 q f.1 → keep q = false)
    (sel : FibTab) (answer : BitVec 256 → Answer)
    (line : ∀ n ≤ i, d.line (r m) n = base + (n : Salt))
    (background : ∀ n ≤ i, h (msg (d.line (r m) n) m) =
      sel ((d.line (r m) n,m),H (d.line (r m) n,m)))
    (support : ∀ n ≤ i, decoded mark keep answer
      (sel ((d.line (r m) n,m),H (d.line (r m) n,m))) = H (d.line (r m) n,m)) :
    Winner (scanOf mark visit m base h fs keep (fun n => answer (raw m base h n)) off)
      d r H m i := by
  apply Success.winner off a span kept
  intro n hn
  change H (d.line (r m) n,m) = decoded mark keep answer (raw m base h n)
  have same := background n hn
  rw [line n hn] at same
  have val := support n hn
  rw [line n hn] at val
  rw [line n hn,raw,same,val]

#print axioms Success.installed
end
end Alias29.U2752.SignerLog.Reader.CapReplay
