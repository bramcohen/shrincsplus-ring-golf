import Uniform2754ChainRepairNames
import Uniform2754ChainRepairReserve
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


namespace Coins

variable {Y : Wide.Repair.Offer (Fin n)}
theorem sameTicket (x : Wide.Repair.Row (Fin n)) (d : (x.map Prod.fst).Nodup)
    {i : Fin n} {t u : Wide.Ticket} (v : (i,t)∈x) (w : (i,u)∈x) : t=u := by
  induction x with
  | nil => contradiction
  | cons p x ih =>
    obtain ⟨a,l⟩ := List.nodup_cons.mp d
    rcases List.mem_cons.mp v with rfl|v1
    · rcases List.mem_cons.mp w with e|g
      · exact (Prod.mk.inj e).2.symm
      exact (a (List.mem_map.mpr ⟨_,g,rfl⟩)).elim
    rcases List.mem_cons.mp w with rfl|w1
    · exact (a (List.mem_map.mpr ⟨_,v1,rfl⟩)).elim
    exact ih l v1 w1

theorem named (h : (labelSeq Y).Nodup) (p : Fin n × Wide.Ticket) (e : p∈Y.flatten) :
    booked Y p.1=some p.2 := by
  unfold booked
  rw [dif_pos (show ∃ t,(p.1,t)∈Y.flatten from ⟨p.2,e⟩)]
  exact congrArg some (sameTicket _ h (Exists.choose_spec (show ∃ t,(p.1,t)∈Y.flatten from ⟨p.2,e⟩)) e)

def evolve (s : ℕ) : List Wide.Ticket → (ℕ → ℚ) → ℚ
  | [],f => f 0
  | t::ts,f => evolve s ts (fun j => markedFee s t 1 false * f j + markedFee s t 1 true * f (j+1))

theorem evolveEq (s : ℕ) (x : Wide.Repair.Row (Fin n)) (d : (x.map Prod.fst).Nodup)
    (a : ∀ p∈x,booked Y p.1=some p.2) (f : ℕ → ℚ) :
    (∑ L∈(x.map Prod.fst).toFinset.powerset,
      (∏ i∈(x.map Prod.fst).toFinset,Credit.bill s .dark (booked Y i) (decide (i∈L))) * f L.card) =
    evolve s (x.map Prod.snd) f := by
  induction x generalizing f with
  | nil => simp [evolve]
  | cons p x ih =>
    obtain ⟨m,b⟩ := List.nodup_cons.mp d
    have u : p.1∉(x.map Prod.fst).toFinset := by simpa using m
    have k := a p List.mem_cons_self
    rw [List.map_cons,List.toFinset_cons,sum_powerset_insert u,←sum_add_distrib,
      List.map_cons,evolve,←ih b (fun z y => a z (List.mem_cons_of_mem _ y))]
    apply sum_congr rfl
    intro L h
    have o : p.1∉L := fun e => u (mem_powerset.mp h e)
    have eq : (∏ i∈(x.map Prod.fst).toFinset,
        Credit.bill s .dark (booked Y i) (decide (i∈insert p.1 L))) =
        (∏ i∈(x.map Prod.fst).toFinset,Credit.bill s .dark (booked Y i) (decide (i∈L))) := by
      refine prod_congr rfl fun i y => ?_
      have ne : i≠p.1 := fun e => u (e ▸ y)
      simp [ne]
    rw [prod_insert u,prod_insert u,eq,card_insert_of_notMem o,k,decide_eq_false o,
      decide_eq_true (mem_insert_self _ _)]
    have same (c : Bool) : Credit.bill s .dark (some p.2) c = markedFee s p.2 1 c := rfl
    rw [same,same]
    ring

theorem reserveEq (s a k N : ℕ) (E : ℕ → ℕ → ℚ) (d : (labelSeq Y).Nodup) :
    backstop s a k N Y E =
      evolve s (tags Y).flatten (fun j => reserves s a k j (N-a-(tags Y).flatten.length) E) := by
  unfold labelSeq at d
  have c : (marksOf Y).card=(tags Y).flatten.length := by
    rw [marksOf,List.toFinset_card_of_nodup d,flattenTags,List.length_map,List.length_map]
  rw [backstop,c,flattenTags]
  exact evolveEq s Y.flatten d (named d) (fun j => reserves s a k j (N-a-(Y.flatten.map Prod.snd).length) E)
#print axioms reserveEq
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

