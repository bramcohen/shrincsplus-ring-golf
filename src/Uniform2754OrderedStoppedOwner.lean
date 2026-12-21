import Uniform2754OrderedStopped36
import Uniform2754ChainOrderedProofPruned
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired

namespace Stopping

theorem preserved (k : Fin 3) (x : Ticket) (d t : ℕ) :
    SamePast k 35 x (force 35 d t x) := by
  have past (i : ℕ) (h : i<36) : Event.turn (force 35 d t x) i = Event.turn x i := by
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [force,setAt]
      split_ifs <;> first | exact ih | rw [toggleTurn,if_neg (by omega),ih]
  refine ⟨?_,past 35 (by decide),?_⟩
  · clear past
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [force,setAt]
      split_ifs <;> exact ih
  intro i hi
  induction i with
  | zero =>
    clear past
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [force,setAt]
      split_ifs <;> exact ih
  | succ i ih =>
    rw [Path.follows,Path.follows,ih (by omega)]
    exact congrArg _ (past _ (by omega))

theorem pastForce {y : Ticket} (q : SamePast k 35 x y) (d t : ℕ) :
    SamePast k 35 x (force 35 d t y) := by
  have a := preserved k y d t
  exact ⟨a.owner.trans q.owner,a.turns.trans q.turns,
    fun i h => (a.sites i h).trans (q.sites i h)⟩

theorem close36 {u : Ticket} (q : SamePast k 35 x u) (v : Population k n 35 x) (e : realization k x 35 h b xs)
    (height : h ≤ 11) (short : xs.length ≤ 8)
    (z : Cover.Mark (Fin n)) (stop : xs.getLast? = some z)
    (live : Finset (Fin n)) (real : Reentry.Uniform2754.HighSource.history v.H b) :
    (∑ d ∈ range (z.i+1), (∑ a ∈ Fintype.piFinset (estate v xs x live),
      avg (finalMean (Event.path k (force 35 d (len z.i d) u)) (Event.path k ∘ a))) / 2^(len z.i d)) ≤
       (∏ j, ticketMass v xs live j) *
       withRole z.key 35 z.i (ticketStatus xs live) (ticketRate (p:=35) v xs live) .centered := by
  have mem := List.mem_of_getLast? stop
  have own := owns mem
  have depth := Cover.levels e height _ mem
  have eq := uniqueHead e height (by omega) z mem rfl
  have free := labelStable v e height (by omega) (by omega) z.key
  rw [←eq] at free
  let U := estate v xs x live
  have sel : U z.key = batchOf (marked v xs z.key) := if_pos own
  have start (d : ℕ) (_dg : d ≤ z.i) (y : Ticket) (hy : y ∈ U z.key) :
      (firstFrame k (force 35 d (len z.i d) u) 35).atSite z.i
        ((Event.path k y).site (36+z.i)) (1024+size z.i) := by
    rw [sel] at hy
    have l := labelPoint v z.key own y hy
    rw [←eq,(endMark e z mem).mpr stop] at l
    rw [pastFrame (pastForce q d (len z.i d))]
    exact l
  have ne : (U z.key).Nonempty := by
    rw [sel]
    refine ⟨b z.key,(takeTicket _ _).mpr ⟨real _,?_⟩⟩
    intro a m hkey
    rw [←hkey]
    exact (Cover.Band.Trail.after _ e _ m).1.2.2.2
  have h := paid36 (k:=k) z.key u U _ sel free (free.later (by omega)) (by omega) start
    (ticketStatus xs live) (ticketMass v xs live) (ticketRate (p:=35) v xs live)
    (fun d _ j ej => by
      have a := individual (p:=35) v e height (by change 35+h≤46;omega) (by omega)
        (by decide) (by decide) z stop (pastForce q d (len z.i d)) live j ej
      unfold estate at a
      unfold atStart at a
      rw [(pastForce q d (len z.i d)).sites 36 le_rfl] at a
      exact a) ne
  have mass : (fun j => if j=z.key then ((U z.key).card:ℚ) else ticketMass v xs live j) =
      ticketMass v xs live := by
    funext j
    by_cases q : j=z.key
    · subst j;rw [if_pos rfl,sel,ticketMass,if_pos own]
    exact if_neg q
  dsimp only at h
  rw [mass] at h
  exact h
theorem pairPopulation {u : Ticket} (q : SamePast k 35 x u) (v : Population k n 35 x) (e : realization k x 35 h b xs)
    (height : h ≤ 11) (short : xs.length ≤ 8)
    (z : Cover.Mark (Fin n)) (stop : xs.getLast? = some z)
    (real : Reentry.Uniform2754.HighSource.history v.H b) :
    (∑ d ∈ range (z.i+1), finalBatch (populationBatch v xs) k (force 35 d (len z.i d) u)/2^(len z.i d)) ≤
      ∑ live ∈ pruned v xs, (∏ j, ticketMass v xs live j) *
       withRole z.key 35 z.i (ticketStatus xs live) (ticketRate (p:=35) v xs live) .centered := by
  have eq (d : ℕ) (live : Finset (Fin n)) :
      estate v xs (force 35 d (len z.i d) u) live = estate v xs x live := by
    funext j
    unfold estate atStart
    rw [(pastForce q d (len z.i d)).sites 36 le_rfl]
  have study (d : ℕ) := prunedSum v xs (pastForce q d (len z.i d)) le_rfl
  simp_rw [study,eq,sum_div]
  rw [sum_comm]
  apply sum_le_sum
  intro live _
  exact close36 q v e height short z stop live real
#print axioms pairPopulation
end Stopping
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
