import Uniform2754ChainRepairPhysicalBody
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

structure Bin (n : ℕ) where
  Y : Body n
  M : Finset (Fin n)
  P : Census
  j : ℕ
  r : ℕ
  k : ℕ
instance : DecidableEq (Bin n) := Classical.typeDecidableEq _

def groupOf (g s : ℕ) (u : Leg n) : Bin n :=
  let o := u.kinds g s
  ⟨body u,markers o u.next,census u.next,taken o u.next .b,taken o u.next .c,taken o u.next .d⟩

def Bin.bill (g s : ℕ) (b : Bin n) :=
  let w := b.Y.stat g s b.M
  w.rank*w.marker*directScale s^(b.j+(b.r+b.k)-w.returns)*(1/3:ℚ)^b.k

def Bin.count (g s : ℕ) (b : Bin n) :=
  mult (decide (s=32)) b.P (exits (b.Y.ops g s)).card b.M.card b.j b.r b.k

variable {g : ℕ} {u : Leg n} {z : Lanes n} {b : Bin n}

theorem groupFits (eq : groupOf g s u=b)
    (start : u.source g s=z) (yes : ∀ i,(u.kinds g s i).agrees (u.next i)) :
    Match (b.Y.ops g s) z (decide (s=32)) b.P b.M b.j b.r b.k u.next := by
  subst b
  exact ⟨⟨yes,start⟩,rfl,rfl,rfl,rfl,rfl⟩

theorem uniformSize {U : Finset (Leg n)}
    (same : ∀ u∈U,groupOf g s u=b)
    (start : ∀ u∈U,u.source g s=z)
    (ok : ∀ u∈U,∀ i,(u.kinds g s i).agrees (u.next i)) :
    U.card ≤ b.count g s := by
  refine matching (a:=z) (f:=Leg.next) ?_ (fun u hu => groupFits (same u hu) (start u hu) (ok u hu))
  intro u hu y hy e
  have h : body u=body y := congrArg Bin.Y ((same u hu).trans (same y hy).symm)
  cases u;cases y
  simp only [body,Body.mk.injEq] at h
  simp only [Leg.mk.injEq]
  exact ⟨h.1,h.2.1,h.2.2,e⟩

theorem singleValue (stop : s+4≤36)
    (yes : ∀ i,(u.kinds g s i).agrees (u.next i)) :
    u.cost g s = (groupOf g s u).bill g s := exactCost u g stop yes

theorem wholeBin {U : Finset (Leg n)} (stop : s+4≤36)
    (T : Table) (nonneg : good T) (same : ∀ u∈U,groupOf g s u=b)
    (start : ∀ u∈U,u.source g s=z)
    (ok : ∀ u∈U,∀ i,(u.kinds g s i).agrees (u.next i)) (has : U.Nonempty) :
    ∑ u∈U,u.cost g s * ((scale (census u.next):ℚ)*T (census u.next)) ≤
      (b.count g s:ℚ)*b.bill g s*((scale b.P:ℚ)*T b.P) := by
  obtain ⟨i,hi⟩ := has
  have nn : 0≤b.bill g s := by
    rw [←same i hi,←singleValue stop (ok i hi)]; exact Leg.costNN ..
  have e (u) (hu : u∈U) : census u.next=b.P := congrArg Bin.P (same u hu)
  calc
    _ = ∑ _∈U,b.bill g s*((scale b.P:ℚ)*T b.P) := by
      exact sum_congr rfl fun u hu => by rw [e u hu,singleValue stop (ok u hu),same u hu]
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,←mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (uniformSize same start ok)) nn) (mul_nonneg (Nat.cast_nonneg _) (nonneg _))

#print axioms wholeBin
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

