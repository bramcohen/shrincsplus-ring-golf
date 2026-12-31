import Uniform2752InteriorDrawRate

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000
noncomputable section
variable {k : Fin 3} {q : ℕ}

def chooseQuote (hq : 0 < q) (Q : Case → Program.Trace State 11 → ℕ)
    (d : Desc k q) : ℕ :=
  if h : (descKey d).Valid k q then
    let c := (PathKey.unique h selected hq).exists.choose
    Q c (trace c d)
  else 0

def traceRate (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (Q : Case → Program.Trace State 11 → ℕ) (a : Bucket q) (r : Ticket) :=
  chooseQuote (by omega : 0 < q) Q
    (((fromTickets k q lo hi (menuAt q 0)).family.data a r).base)

theorem traceRate_eq (lo : 4 ≤ q) (hi : q ≤ 28)
    (Q : Case → Program.Trace State 11 → ℕ)
    {a : Bucket q} {r : Ticket} {x : Desc k q} {c : Case}
    (hc : c ∈ cases selected k q)
    (hm : (descKey x).Matches selected k q c)
    {R : Bucket q → Ticket → ℕ}
    (nz : (drawSource k q lo hi R).family.mass x a r ≠ 0) :
    traceRate k q lo hi Q a r = Q c (trace c x) := by
  let F := (drawSource k q lo hi R).family
  let d := (F.data a r).base
  have hq : 0 < q := by omega
  change F.mass x a r ≠ 0 at nz
  obtain ⟨event,_,same⟩ := support_fields nz c
  have h : (descKey d).Valid k q := F.valid a r event
  rw [Family.mass, if_pos event] at nz
  have key : descKey x = descKey d := (F.data a r).key_of_mass nz
  rw [key] at hm
  have unique := PathKey.unique h selected hq
  have chosen : unique.exists.choose = c :=
    unique.unique unique.exists.choose_spec ⟨hc,hm⟩
  change chooseQuote hq Q d = _
  rw [chooseQuote, dif_pos h]
  change Q unique.exists.choose (trace unique.exists.choose d) = _
  rw [chosen]
  exact congrArg (Q c) same.symm

#print axioms traceRate_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
