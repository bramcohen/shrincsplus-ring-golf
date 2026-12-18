import Uniform2754ChainRepairPhysicalRibbon
import Uniform2754ChainRepairPhysicalChartMass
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
variable {I : Type} [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

open Wide.Repair.Hybrid
variable {g q f : ℕ} {M : Policies} {z : Lanes n} {b c : Bin n}
variable {x : Chart n} {U : Finset (Bin n)}

structure Strip where
  centers : List Run
  fresh : List Run
  mask : List (Fin 4)
  layout : List Hybrid.Sketch
  sizes : Sizes
  w : Rolling.Block

structure Anonymous where
  strip : Strip
  P : Census
  j : ℕ
  r : ℕ
  k : ℕ

instance : DecidableEq Strip := Classical.typeDecidableEq _
instance : DecidableEq Anonymous := Classical.typeDecidableEq _

def anon (z : Lanes n) (x : Chart n) : Anonymous :=
  ⟨⟨ribbon x.run (find z .centered),ribbon x.run (x.new z),x.mask,x.layout,x.sizes,x.w⟩,
    x.P,x.j,x.r,x.k⟩

theorem anon_unique {y : Chart n} (hx : x.real g q f s M z) (hy : y.real g q f s M z)
    (e : anon z x=anon z y) (l : x.new z=y.new z) : x=y := by
  simp only [anon,Anonymous.mk.injEq,Strip.mk.injEq] at e
  obtain ⟨⟨h,k,d,t,u,v⟩,p,a,b,c⟩ := e
  rw [←l] at k
  have eq : x.run=y.run := by
    funext i
    by_cases m : i∈participants x.run
    · rw [participants_eq hx,mem_union] at m
      exact m.elim (ribbon_inj h) (ribbon_inj k)
    have n : i∉participants y.run := by rwa [participants_eq hy,←l,←participants_eq hx]
    simp [participants] at m n
    rw [m,n]
  cases x; cases y
  rw [Chart.mk.injEq]; exact ⟨eq,d,t,u,v,p,a,b,c⟩

def Anonymous.cost (s : ℕ) (y : Anonymous) :=
  let w := y.strip.w
  (Rolling.weight y.P.b y.P.c y.P.d y.j y.r y.k *
    localFee (decide (s=32)) w (y.j+(y.r+y.k))) /
    ((perm y.strip.sizes:ℚ) * w.fresh.factorial)

theorem anon_nn (h : x.real g q f s M z) : 0≤(anon z x).cost s := by
  obtain ⟨b,hb,rfl⟩ := h
  have e := (chartLaw hb).1
  refine div_nonneg (mul_nonneg ?_ (localNN _ e _)) ?_
  · unfold Rolling.weight; positivity
  exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
#print axioms anon_unique
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

