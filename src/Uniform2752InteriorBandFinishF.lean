import Uniform2752InteriorBandFlagSite
import Uniform2752InteriorBandReuse

/-! Reuse eight-flag words and the packed guard. See InteriorFinish2752.md. -/
namespace Uniform2752InteriorBandRates
open Uniform2752InteriorBandTransportCheck Uniform2752InteriorBandTransportCheckG
set_option autoImplicit false

def guard44 (K : Consts) (I : Inputs) (v : Cache.Donors) (f : Nat) :=
  let b := basic I.u I.q 44
  if b.1 = 0 then 0
  else
    let a := radd b ((I.e + 0 + 2 * I.e), 1)
    let a := if I.j + 10 ≤ 44 ∧ 44 ≤ I.j + 19 then radd a (I.direct.getD (44-I.j) (0,1)) else a
    cdiv (K.u * (a.1 * K.alpha + reuse v 44 11 f true * a.2)) (a.2 * K.alpha)

theorem guard44_eq (K : Consts) (I : Inputs) (T : Tables) (v : Cache.Donors) (f : Nat)
    (hg : I.tables true = FG) :
    guard44 K I v f = siteT K I T v 44 11 f true := by
  unfold guard44 siteT
  rw [reuse_eq,hg]
  rfl

def finishFT (K : Consts) (I : Inputs) (T : Tables) (sel : List (List Nat)) (charges : List (List (Nat × Nat))) : Rates :=
  let arrivals := [1, 3, 5, 7].map fun f => (List.range 44).map fun s => flagSite K I T sel s (s / 4) f
  let guard := [3, 7].map fun f => cdiv (guard44 K I sel f) K.u
  let block := I.j / 4
  let bound := fun f start stop =>
    cdiv (vmax ((List.range (stop - start)).map fun i => flagSite K I T sel (start + i) block f)) K.u
  let cut := 4 * block + 11
  let stop := I.j + (if I.triple then 3 else 10)
  let front := (List.range 8).map fun f => (bound f (I.j + 1) (min stop cut), bound f cut stop)
  ⟨charges, arrivals, front, guard⟩

theorem finishFT_eq (K : Consts) (I : Inputs) (T : Tables) (v : Cache.Donors)
    (charges : List (List (Nat × Nat))) (hg : I.tables true = FG) :
    finishFT K I T v charges = finishT K I T v charges := by
  simp only [finishFT,finishT,flagSite_eq,siteF_eq,guard44_eq K I T v _ hg]

def finishF (K : Consts) (I : Inputs) (v : Cache.Donors) (charges : List (List (Nat × Nat))) :=
  finishFT K I (bandTables I v) v charges

theorem finishF_eq (K : Consts) (I : Inputs) (v : Cache.Donors) (charges : List (List (Nat × Nat)))
    (hn : I.tables false = FN) (hg : I.tables true = FG) :
    finishF K I v charges = finish K I v charges := by
  rw [finishF,finishFT_eq K I _ v charges hg,finishT_eq K I v charges hn]

#print axioms guard44_eq
#print axioms finishFT_eq
#print axioms finishF_eq
end Uniform2752InteriorBandRates
