import Uniform2754HighSourceOrderedEventOrdDrawStable
import Uniform2754HighSourceOrderedEventOrdDrawRestrict

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (k : Fin 3) (x : Ticket) (b : Fin 11)

def uniformRow (i : Helper) : RankRow (WordIndex b) :=
  { wordRow b x i with mass := fun _ => 1 / Fintype.card (WordIndex b) }

def readyFree (i : Helper) : Prop := Ready b x i k ∧ freeWord b i.rank

theorem factor_word (i : Helper) (hi : readyFree k x b i) (u : WordIndex b) :
    (withHistory (wordRow b x i)).mass u =
      probability i.keep * (uniformRow x b i).mass u := by
  change 1 * probability (fun y => i.keep y ∧ readWord b y = u) =
    probability i.keep * (1 / Fintype.card (WordIndex b))
  rw [history_mass k x b i.rank i.keep hi.2 hi.1.history,one_mul,←mul_div_assoc,mul_one]

theorem factor_mix (xs : List Helper) (h : ∀ i ∈ xs, readyFree k x b i)
    (F : List Helper → ℚ) :
    mix ((xs.map (wordRow b x)).map withHistory) F =
      (xs.map (fun i => probability i.keep)).prod * mix (xs.map (uniformRow x b)) F := by
  induction xs generalizing F with
  | nil => simp [mix]
  | cons i xs ih =>
    simp only [List.map_cons,List.prod_cons,mix]
    rw [mul_sum]
    apply sum_congr rfl
    intro u _
    rw [factor_word k x b i (h _ (by simp)),ih (fun j hj => h j (List.mem_cons_of_mem _ hj))]
    exact mul_mul_mul_comm _ _ _ _

#print axioms factor_mix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
