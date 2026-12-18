import Uniform2754ChainRepairPhysicalTransfer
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

/-! Why these primed copies exist.

The repository's `rollingPrice` chain (`complete`/`tightComplete` … `rollingPrice`) and
`CarrierBridge.transfer` average over the target tape `t` with seed pools `S : Fin n → Finset Seed`
that do not depend on `t`, while `initial : ∀ t i, ready (goal B t) s (S i) (C t i)` must hold for
every `t`. A hot lane needs `C = ordinary (center M)`, whose `ready` forces
`(play x).site s = (goal B t).site s` for every pool seed and every `t`. For `s > B` the goal
site at `s` depends on `t`: with `B = 5`, `s = 8`, the all-`false` tape and the tape with only
index 40 (`bitAt · 5`) set give goal sites `0` and `4` at date 8. So the pool of a hot lane is
empty, `pool` fails, and the start-side close is vacuous (Uniform2754HighLoadCarrierVacuity.md).
The only step of the chain that mixes tapes is the bonus re-randomization `renewed`/`refreshed`,
which moves `t` to `Coins.shift b t` (tape indices 0 and 1, dates 45 and 44 only). These copies
take tape-indexed pools `S : Tape → Fin n → Finset Seed` with `inv : S (Coins.shift b t) = S t`,
`ok : stable (S t i)` and `initial : ∀ t i, ready (goal B t) s (S t i) (C t i)`; everything else
is unchanged. Statements are textually parallel to the originals (name with a prime). -/

namespace Coins

/-- `wholeMean` with tape-indexed pools. -/
def wholeMean' (S : Tape → Fin n → Finset Seed) (f : Round n → ℚ) :=
  avg (fun v => avg (fun t => ∑ x∈Fintype.piFinset (S t),f (v,t,x)))

/-- The sum over the fibred set `{(v,t,x) | x ∈ S t}`. -/
theorem tapeFiberSum {V T X : Type} [Fintype V] [Fintype T] [Fintype X] (S : T → Finset X)
    (f : V × T × X → ℚ) :
    ∑ z∈(univ : Finset (V × T × X)).filter (fun z => z.2.2∈S z.2.1),f z =
      ∑ v,∑ t,∑ x∈S t,f (v,t,x) := by
  simp only [Finset.sum_filter,Fintype.sum_prod_type,Finset.sum_ite_mem,Finset.univ_inter]

/-- The count of the fibred set, as a mean. -/
theorem countFiber {V T X : Type} [Fintype V] [Fintype T] [Fintype X] [Nonempty V] [Nonempty T]
    (S : T → Finset X) (P : V × T × X → Prop) :
    (((univ : Finset (V × T × X)).filter (fun z => z.2.2∈S z.2.1 ∧ P z)).card : ℚ) =
      avg (fun v => avg (fun t => ∑ x∈S t,(if P (v,t,x) then (1:ℚ) else 0))) *
        Fintype.card V * Fintype.card T := by
  rw [←sum_boole]
  simp only [Fintype.sum_prod_type,ite_and,Finset.sum_ite_mem,Finset.univ_inter,avg,←sum_div]
  rw [div_mul_cancel₀ _ (by positivity),div_mul_cancel₀ _ (by positivity)]

theorem renewGeneral' {V T X Y : Type} [Fintype V] [Fintype T] [Fintype X] [Fintype Y] [Nonempty Y]
    (S : T → Finset X) (f : V × T × X → ℚ) (p : (V × T × X) × Y → (V × T × X) × Y)
    (e : Function.Involutive p)
    (m : ∀ v t,∀ x∈S t,∀ b,(p ((v,t,x),b)).1.2.2∈S (p ((v,t,x),b)).1.2.1) :
    avg (fun v => avg (fun t => ∑ x∈S t,f (v,t,x))) =
    avg (fun b => avg (fun v => avg (fun t => ∑ x∈S t,f (p ((v,t,x),b)).1))) := by
  let D : Finset (V × T × X) := (univ : Finset (V × T × X)).filter (fun z => z.2.2∈S z.2.1)
  have u (z : V × T × X) (h : z∈D) (b : Y) : (p (z,b)).1∈D :=
    mem_filter.mpr ⟨mem_univ _,m z.1 z.2.1 z.2.2 (mem_filter.mp h).2 b⟩
  have v := exchange D f p e u
  simp only [D,tapeFiberSum,avg] at v
  simp only [avg,←sum_div]
  rw [v]
  ring

theorem renewed' {S : Tape → Fin n → Finset Seed} (h : ∀ t i,stable (S t i))
    (inv : ∀ (b : Bonus n) t,S (Coins.shift b t)=S t) (f : Round n → ℚ) :
    wholeMean' S f = avg (fun b : Bonus n => wholeMean' S (fun z => f (flip (z,b)).1)) := by
  refine renewGeneral' (fun t => Fintype.piFinset (S t)) f flip reverse ?_
  intro v t x u b
  show shifts b x∈Fintype.piFinset (S (Coins.shift b t))
  rw [inv]
  exact Fintype.mem_piFinset.mpr fun i => h t i _ (Fintype.mem_piFinset.mp u i) _
#print axioms renewed'
end Coins

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths

theorem refreshed' (S : Tape → Fin n → Finset Seed) (ok : ∀ t i,stable (S t i))
    (inv : ∀ (b : Bonus n) t,S (Coins.shift b t)=S t)
    (F : DrawRanks n → Tape → (Fin n → Seed) → Prop) (T : Finset (Fin n)) :
    wholeMean' S (fun z => Contacts.Masks.ind (F z.1 z.2.1 z.2.2)) =
      avg (fun v => avg (fun t => avg (fun A => avg (fun b : Bonus n =>
        ∑ x∈Fintype.piFinset (S t),Contacts.Masks.ind
          (F (refresh (switchRanks T v A) b) (Coins.shift b t) (shifts b x)))))) := by
  rw [renewed' ok inv]
  unfold wholeMean'
  rw [avgSwap]
  rw [averageEarlier T]
  apply congrArg avg
  funext v
  simp_rw [avgSwap (I:=Bonus n) (J:=Tape)]
  rw [avgSwap]
  apply congrArg avg
  funext t
  rfl

#print axioms countFiber
#print axioms refreshed'
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
