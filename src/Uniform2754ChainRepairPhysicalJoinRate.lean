import Uniform2754ChainRepairPhysicalBin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [Fintype I] [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

variable {g : ℕ} {b : Bin n} {u : Leg n} {z : Lanes n}

def Bin.normalized (g s : ℕ) (b : Bin n) :=
  let e := decide (s=32)
  let w := b.Y.stat g s b.M
  (residual e b.P b.j b.r b.k:ℚ) * Rolling.weight b.P.b b.P.c b.P.d b.j b.r b.k *
    localFee e w (b.j+(b.r+b.k))

theorem depEq (g d : ℕ) (Y : Body n) (M : Finset (Fin n)) :
    (exits (Y.ops g d)).card=(Y.stat g d M).departures :=
  countDepart (p:=fun _ => .none) _

theorem massEq (g s : ℕ) (b : Bin n) (j : b.j≤ b.P.b) (r : b.r≤ b.P.c) (k : b.k≤ b.P.d)
    (x : ℚ) :
    (b.count g s:ℚ)*b.bill g s*((scale b.P:ℚ)*x) = b.normalized g s * x := by
  let w := b.Y.stat g s b.M
  let e := decide (s=32)
  have norm := normalize j r k e w.departures w.returns
  have rate : directScale s = 1/(if e then (256:ℚ) else 512) := by
    simp [directScale,e]
  have cast := congrArg (fun t : ℕ => (t:ℚ)) norm
  push_cast at cast
  have eq : b.count g s=mult e b.P w.departures w.returns b.j b.r b.k := by
    rw [Bin.count,depEq g s b.Y b.M]
    rfl
  rw [eq,show ∀ a b c d : ℚ,a*b*(c*d)=a*c*b*d from fun _ _ _ _ => by ring,cast]
  dsimp only [Bin.normalized,Rolling.weight,localFee,Rolling.release,Bin.bill,w,e] at rate ⊢
  rw [rate]
  ring

theorem massOf {U : Finset (Leg n)} (stop : s+4≤36)
    (T : Table) (nonneg : good T) (same : ∀ u∈U,groupOf g s u=b)
    (start : ∀ u∈U,u.source g s=z)
    (ok : ∀ u∈U,∀ i,(u.kinds g s i).agrees (u.next i)) (has : U.Nonempty) :
    ∑ u∈U,u.cost g s * ((scale (census u.next):ℚ)*T (census u.next)) ≤
      b.normalized g s*T b.P := by
  refine (wholeBin stop T nonneg same start ok has).trans (le_of_eq ?_)
  obtain ⟨i,hi⟩ := has
  have e := same i hi
  subst b
  exact massEq g s (groupOf g s i) (leB (i.kinds g s) i.next) (leC (i.kinds g s) i.next) (leD (i.kinds g s) i.next) _

#print axioms massOf
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

