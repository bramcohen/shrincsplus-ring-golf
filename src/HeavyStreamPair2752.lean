import HeavyStreamLoss2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool.Stream

variable (r : Row) (t cut : ℕ)

def bundle (a : Store) (x : State × ℕ) :=
  ((edges LastRank.oracle r t x).map (parcel r (t+1))).foldl push a

theorem bundle_eq (l : Layer) (a : Store) :
    l.foldl (bundle r t) a = ((frontier r t l).map (parcel r (t+1))).foldl push a := by
  induction l generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp only [frontier,List.flatMap_cons,List.map_append,List.foldl_append,bundle]

def pair (p : Snapshot) : Snapshot :=
  let a := (keepLayer cut p.1).foldl (bundle r t) {}
  let x := p.2 + value pendingWeight (dropLayer cut p.1)
  (finish r (t+1) (contents a),grow r (t+1) (grow r t x))

theorem pair_eq (p : Snapshot) (phase : t%4 = 2) (lt : t < r.last) :
    pair r t cut p = tick r cut (t+1) (tick r cut t p) := by
  have op : closing r t = false := by simp [closing,phase,lt.ne]
  have ph : (t+1)%4 = 3 := by omega
  have cl : closing r (t+1) = true := by simp [closing,ph]
  have no : t%4 ≠ 3 := by omega
  have nil : value pendingWeight [] = 0 := rfl
  simp only [pair,bundle_eq,tick,keep,omitLayer,if_neg no,if_pos ph,
    advance,op,cl,Bool.false_eq_true,if_false,if_true,if_pos phase,grouped,build,nil,add_zero]

#print axioms bundle_eq
#print axioms pair_eq
end ClosePool.Stream
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
