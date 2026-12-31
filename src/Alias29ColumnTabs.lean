import Alias29ColumnSecurity
namespace Alias29.TableRun
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open scoped ENNReal
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]
def accDist (P : Prm G D) : ProbComp (Option D) :=
 P.acc >>= fun b => if b then P.dist >>= fun g => pure (some g) else pure none
def ewalk (P : Prm G D) (m : Msg) (r0 : G) (V : G × Msg → Option D) :
    Nat → Nat → (G × Msg → Option (Option D)) → Option G × (G × Msg → Option (Option D))
 | 0, _, cache => (none, cache)
 | n + 1, i, cache =>
     match cache (P.line r0 i, m) with
     | some _ => ewalk P m r0 V n (i + 1) cache
     | none =>
       match V (P.line r0 i, m) with
       | some _ => (some (P.line r0 i), cache)
       | none => ewalk P m r0 V n (i + 1) (Function.update cache (P.line r0 i, m) (some none))
def walkCore (c : Core G Msg D) (m : Msg) (w : Option G × (G × Msg → Option (Option D))) : Core G Msg D :=
 { c with cache := w.2, mst := Function.update c.mst m (match w.1 with | none => .noHon | some x => .hidden x) }
def etouch (P : Prm G D) (m : Msg) (r0t : Msg → G) (V : G × Msg → Option D) (c : Core G Msg D) :
    Core G Msg D :=
 match c.mst m with
 | .untouched => walkCore c m (ewalk P m (r0t m) V P.T 0 c.cache)
 | _ => c
def ehqFresh (V : G × Msg → Option D) (r : G) (m : Msg) (c : Core G Msg D) : Option D × Core G Msg D :=
 match c.cache (r, m) with
 | some a => (a, c)
 | none =>
   match V (r, m) with
   | some g => (some g, { c with cache := Function.update c.cache (r, m) (some (some g)), tag3 := (r, m, g) :: c.tag3 })
   | none => (none, { c with cache := Function.update c.cache (r, m) (some none) })
def ehqLookup (V : G × Msg → Option D) (r : G) (m : Msg) (c : Core G Msg D) : Option D × Core G Msg D :=
 match c.mst m with
 | .hidden x =>
     if r = x then
      (match V (x, m) with
       | some g => (some g, earlyUpd m x g c)
       | none => (none, c))
     else ehqFresh V r m c
 | .earlyHit x g _ => if r = x then (some g, c) else ehqFresh V r m c
 | .signedFresh x g => if r = x then (some g, c) else ehqFresh V r m c
 | .signedEarly x g _ => if r = x then (some g, c) else ehqFresh V r m c
 | _ => ehqFresh V r m c
def esignLookup (V : G × Msg → Option D) (m : Msg) (c : Core G Msg D) : Option (G × D) × Core G Msg D :=
 match c.mst m with
 | .hidden x =>
     match V (x, m) with
     | some g => (some (x, g), freshUpd m x g c)
     | none => (none, c)
 | .earlyHit x g k => (some (x, g), { c with mst := Function.update c.mst m (.signedEarly x g k), sd := g :: c.sd })
 | .signedFresh x g => (some (x, g), c)
 | .signedEarly x g _ => (some (x, g), c)
 | _ => (none, c)
def erun (P : Prm G D) (r0t : Msg → G) (V : G × Msg → Option D) :
    Adv G Msg D → Nat → Nat → Core G Msg D → Core G Msg D × Nat
 | .done, _, _, c => (c, 0)
 | .hq r m k, rem, srem, c =>
     match rem with
     | 0 => (c, 0)
     | rem' + 1 =>
       erun P r0t V (k (ehqLookup V r m (etouch P m r0t V c)).1) rem' srem (ehqLookup V r m (etouch P m r0t V c)).2
 | .sign m k, rem, srem, c =>
     match rem, srem with
     | rem' + 1, srem' + 1 =>
       erun P r0t V (k (esignLookup V m (etouch P m r0t V c)).1) rem' srem' (esignLookup V m (etouch P m r0t V c)).2
     | _, _ => (c, 0)
 | .other k, rem, srem, c =>
     match rem with
     | 0 => (c, 0)
     | rem' + 1 => ((erun P r0t V k rem' srem c).1, (erun P r0t V k rem' srem c).2 + 1)
end Alias29.TableRun
