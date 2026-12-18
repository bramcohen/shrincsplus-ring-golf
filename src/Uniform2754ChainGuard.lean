import Uniform2754SmallFinish
namespace Uniform2754.ChainGuard
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Saturate
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000

-- Fold right, so H is applied first, W second, free last.
def schedule (l w h : ℕ) := List.replicate l 6 ++ (List.replicate w 12 ++ List.replicate h 48)

def numerator (k l w h : ℕ) (sq : Bool) :=
  (batch (fun i => cellNum k i sq) (schedule l w h)).a

def value (k l w h : ℕ) (sq : Bool) :=
  (numerator k l w h sq : ℚ)/(denom * 2048^(l+(w+h)))

theorem runEq (k l w h : ℕ) (sq : Bool) :
    run (fun i => cell k i sq) ((schedule l w h).map prob) 0 = value k l w h sq := by
  have v : ∀ L : List ℚ, ∀ i, run (fun r => cell k r sq) L i =
      run (fun r => (cellNum k r sq:ℚ)/denom) L i := by
    intro L
    induction L with
    | nil => exact fun i => (simpleEq ..).trans (reduced k _ sq (min_le_left _ _))
    | cons x L ih => intro i; rw [run,run,ih,ih]
  rw [v,exactNat _ _ (by decide),value,numerator]
  · have e := agrees (fun r => cellNum k r sq) (schedule l w h) 0 (by decide)
    rw [←e,show (schedule l w h).length = l+(w+h) by simp [schedule]]
    rfl
  intro p hp
  simp [schedule,List.mem_replicate] at hp
  omega

variable {H : Type} [Fintype H] [DecidableEq H]

def rate (c : Kind) : ℚ := 6 * tightEdge c / 2048

def qty (s : H → Kind) (S : Finset H) (c : Kind) := (S.filter fun j => s j = c).card

def idle (s : H → Kind) (S : Finset H) :=
  qty s S .center + qty s S .one + qty s S .two

omit [Fintype H] in
theorem schedulePerm (s : H → Kind) (S : Finset H) :
    (S.toList.map fun j => rate (s j)).Perm
      (List.replicate (idle s S) 0 ++ (schedule (qty s S .free) (qty s S .older)
        (qty s S .fresh)).map prob) := by
  induction S using Finset.induction_on with
  | empty => simp [qty,idle,schedule]
  | @insert j S hj ih =>
    have prep : ((insert j S).toList.map fun i => rate (s i)).Perm
        (rate (s j) :: (S.toList.map fun i => rate (s i))) :=
      List.Perm.map (fun i => rate (s i)) (toList_insert hj)
    apply prep.trans
    apply (List.Perm.cons _ ih).trans
    have ins (c) : qty s (insert j S) c = qty s S c + if s j = c then 1 else 0 := by
      unfold qty
      rw [filter_insert]
      split <;> simp [hj]
    have step (x : ℚ) (a b : List ℚ) : (x :: (a ++ b)).Perm (a ++ x::b) :=
      List.perm_middle.symm
    have ii : idle s (insert j S) = idle s S + if tightEdge (s j) = 0 then 1 else 0 := by
      cases e : s j <;> simp [idle,ins,e,tightEdge] <;> omega
    cases e : s j <;> simp [ii,ins,e,schedule,List.replicate_succ,rate,tightEdge,prob] <;> try norm_num
    all_goals first
      | exact step ..
      | exact (step ..).trans (List.Perm.append_left _ (step ..))
      | exact (step ..).trans (List.Perm.append_left _ ((step ..).trans (List.Perm.append_left _ (step ..))))

theorem runPrice (s : H → Kind) (sq : Bool) :
    run (fun i => cell (population s .center) i sq)
      (univ.toList.map fun j => rate (s j)) 0 =
      value (population s .center) (population s .free)
        (population s .older) (population s .fresh) sq := by
  rw [perm _ (schedulePerm s univ),Saturate.quiet,runEq]
  rfl

theorem exactPrice (g : H → Paired.Status) (sq : Bool) :
    tightPrice g sq = value (ChainBins.count g) (cohort g .free).card
      (cohort g .older).card (cohort g .fresh).card sq :=
  runPrice (fun j => kind 11 (g j)) sq

#print axioms exactPrice
end
end Uniform2754.ChainGuard
