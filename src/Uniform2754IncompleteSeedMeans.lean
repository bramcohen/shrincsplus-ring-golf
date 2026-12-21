import Uniform2754IncompleteSeedParts
import Uniform2754IncompleteSeedRate
import Uniform2754IncompleteSeedMoment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000
open _root_.Uniform2754.IncompleteLaw (spec32)

open Cover PhysicalRanks Paths
open _root_.Uniform2754.IncompleteLaw
open _root_.Uniform2754.IncompleteWordZeta _root_.Uniform2754.IncompleteWord

def sample (x : Tuple4) (S k n u z : ℕ) : ℚ :=
  (_root_.Uniform2754.IncompleteEndFold.pick (live (freq x) 0) S k u : ℚ) *
  (_root_.Uniform2754.IncompleteEndFold.pick (unitFresh (freq x)) S n z : ℚ)

theorem sample_eq (t : Fin 11) (ht : t = 9 ∨ t = 10) (x : Fin spec32.r)
    (S : ℕ) (hS : S < 16) (k n u z : ℕ) :
    sample (unpack lastCode x.val) S k n u z =
      let f := rate4 t.val (Fin.cast (show spec32.r = radix t.val by rcases ht with rfl|rfl <;> rfl) x)
        (bits S)
      select8 (partA8 f) (partB8 f) k u * select8 (partX8 f) (partY8 f) n z := by
  simp only [sample,_root_.Uniform2754.IncompleteEndFold.pick,starting _ S hS,
    arriving _ (freq_one _) S hS,select8,partA8,partB8,partX8,partY8,still4,new4,thru4,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,if_true,if_false,Bool.false_eq_true,
    NNRat.cast_mul,NNRat.cast_pow,NNRat.cast_natCast,NNRat.cast_add,NNRat.cast_zero]
  simp only [
    kept_rate t ht x S (.initial 0) (by norm_num [Run.valid]),
    kept_rate t ht x S (.initial 1) (by norm_num [Run.valid]),
    kept_rate t ht x S (.initial 2) (by norm_num [Run.valid]),
    kept_rate t ht x S (.initial 3) (by norm_num [Run.valid]),
    kept_rate t ht x S (.initial 4) (by norm_num [Run.valid]),
    kept_rate t ht x S (.visit 0) (by norm_num [Run.valid]),
    kept_rate t ht x S (.visit 1) (by norm_num [Run.valid]),
    kept_rate t ht x S (.visit 2) (by norm_num [Run.valid]),
    kept_rate t ht x S (.visit 3) (by norm_num [Run.valid]),
    kept_rate t ht x S (.send 0) (by norm_num [Run.valid]),
    kept_rate t ht x S (.send 1) (by norm_num [Run.valid]),
    kept_rate t ht x S (.send 2) (by norm_num [Run.valid]),
    kept_rate t ht x S (.send 3) (by norm_num [Run.valid]),
    kept_rate t ht x S (.joins 0 1) (by norm_num [Run.valid]),
    kept_rate t ht x S (.joins 0 2) (by norm_num [Run.valid]),
    kept_rate t ht x S (.joins 0 3) (by norm_num [Run.valid]),
    kept_rate t ht x S (.joins 0 4) (by norm_num [Run.valid]),
    kept_rate t ht x S (.joins 1 2) (by norm_num [Run.valid]),
    kept_rate t ht x S (.joins 1 3) (by norm_num [Run.valid]),
    kept_rate t ht x S (.joins 1 4) (by norm_num [Run.valid]),
    kept_rate t ht x S (.joins 2 3) (by norm_num [Run.valid]),
    kept_rate t ht x S (.joins 2 4) (by norm_num [Run.valid]),
    kept_rate t ht x S (.joins 3 4) (by norm_num [Run.valid])]

theorem means (t : Fin 11) (ht : t = 9 ∨ t = 10) : MeanLaw t := by
  intro S hS k n u z
  have e := lastMatches.mean (fun x => sample x S k n u z)
  simp only [sample_eq t ht _ S hS] at e
  simp only [mul_assoc]
  change (∑ w ∈ range spec32.count, (spec32.fee w : ℚ) *
      sample (spec32.word w) S k n u z) = _
  rw [←e]
  rcases ht with rfl | rfl <;> rfl

#print axioms means
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
