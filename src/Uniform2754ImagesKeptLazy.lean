import Uniform2754ImagesKeptConstruction
import Alias29ColumnFamilyGd
namespace Alias29.U2754.Images.Kept
open ShrincsGolf OracleComp OracleSpec Alias29.Contest
open Alias29.U2754.Images.Format (Sig)
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000
set_option exponentiation.threshold 24000

open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (secretAt msg start)
noncomputable section
attribute [local irreducible] secretAt msg

open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolfCandidate.Match
open Alias29.Shortage (rsd)
variable (h : Hash) (c : Ctx)
abbrev lazyFee (t : Tr) (k i m : ℕ) :=
  lzy Alias29.Shortage.merkleNodeOf rsd (shp t) m (orcT h c t k i).1

theorem lazy_eq (b n : ℕ) (l r : Tr) (k i m : ℕ) :
    lazyFee h c (.join b n l r) k i m =
      let u := ta h c b l r k i m
      u + lazyFee h c l (k-1) (2*i) ((u+1)/2) +
        lazyFee h c r (k-1) (2*i+1) (u/2) := by
  unfold ta
  rw [E_eq,E_eq,agree_eq,sameNode]
  rfl

theorem lz_length (t : Tr) (k i m : ℕ) :
    (Lz h c t k i m).sz ≤ m + lazyFee h c t k i m := by
  induction t generalizing k i m with
  | tip n =>
    rw [Lz,Lt.sz,List.length_range]
    exact Nat.le_add_right _ _
  | join b n l r il ir =>
    rw [Lz,Lt.sz,lazy_eq]
    have a := il (k-1) (2*i) ((ta h c b l r k i m+1)/2)
    have v := ir (k-1) (2*i+1) (ta h c b l r k i m/2)
    have q := List.length_take_le m (D h c b l r k i)
    dsimp only
    omega

theorem lazy_cost (t : Tr) (k : ℕ) (wf : WFt t)
    (ok : Goodn Alias29.Shortage.merkleNodeOf rsd (shp t) (orcT h c t k 0).1) :
    (asked h (searchP c t k)).length ≤ lazyFee h c t k 0 1 := by
  have g := SearchP.valid_all h c t k 0 ok
  rw [(SearchP.searchP_good h c t k wf g).length_eq]
  cases t with
  | tip => exact Nat.zero_le _
  | join b n l r =>
    obtain ⟨La,Lb,hp,_,d⟩ := search2_spec h c b n l r k
    rcases d with ⟨rfl,rfl,_⟩|⟨_,_,_,bad⟩
    · rw [hp.length_eq,List.length_append,Lt.length_qs,Lt.length_qs,lazy_eq]
      have a := lz_length h c l (k-1) 0 ((ta h c b l r k 0 1+1)/2)
      have v := lz_length h c r (k-1) 1 (ta h c b l r k 0 1/2)
      simp only [Nat.mul_zero,Nat.zero_add]
      omega
    · exact (bad wf g).elim
#print axioms lazy_cost

open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open Alias29.Images.Tree (topLeaves root)
open Alias29.Shortage (rsd tr Ans)
open Alias29.Shortage.Replay (profile physicalRead below_eq)
open Alias29.Shortage.Final (table)
open Uniform2754.Calls.Hypertree (topCalls)
open ShrincsGolfCandidate.Match ShrincsGolfCandidate.Match.Shp
open scoped Classical
attribute [local irreducible] htShape tr Bank.book
set_option synthInstance.maxSize 35000
set_option maxRecDepth 16000
def topFee (s : Shp) (o : Orc Alias29.Shortage.Node Ans s) :=
  if Goodn Alias29.Shortage.merkleNodeOf rsd s o then
    min (lzy Alias29.Shortage.merkleNodeOf rsd s 1 o) 101364
  else 101364

theorem wf_top : WFt (htShape 3) :=
  Alias29.Shortage.Keys.Family.wf _ (by decide +kernel)

theorem search_fee (h : Hash) (xs : List Alias29.Shortage.Node) :
    (asked h (searchP (htCtx 3 0 xs) (htShape 3) 9)).length ≤
      topFee (tr 3) (physicalRead h xs (tr 3)) := by
  rw [← profile,physicalRead,below_eq]
  have bound := SearchP.searchP_calls h (htCtx 3 0 xs) (htShape 3) 9
  rw [Alias29.Images.Tree.hard3] at bound
  unfold topFee
  split
  next good => exact le_min (lazy_cost _ _ _ _ wf_top good) bound
  exact bound

theorem root_fee (sk : SecretKey) (c : Bank.Context) :
    calls (table c) (root sk) ≤ topCalls (Bank.topOf sk c) := by
  rw [root_exact,topCalls,Bank.projects]
  apply Nat.add_le_add_left
  exact search_fee (table c) (topLeaves sk (table c))
#print axioms root_fee

open Finset BigOperators
open Alias29.Images.Tree (seed128)
open Alias29.Images.Tree.Retain (cached)

open Uniform2754.Calls.Digest (pick)
variable (z : Service) (sk : SecretKey)
def LocalMatches := ∀ c : Bank.Context, ∀ v a p, evalWithAnswerFn (table c) (cached sk) = some v →
      pick (initial v).tag a = some p →
    let d := z.localRun sk v a p
    let h := table c
    let w := Bank.searchAttempt (seed128 sk) (env h) (model sk h) a p
               (Bank.rawSearch c) (Uniform2754.Calls.Fixed.path p (trees sk h))
    calls h d ≤ w.calls ∧ w.retry = retryOf (evalWithAnswerFn h d)
theorem local_tail (m : Message) (a : LocalMatches z sk) :
    let p := 𝔼 c, if Alias29.Cycles.cutoff < paid (service z) sk m c then (1:ℝ) else 0
    p ≤ 1/(2:ℝ)^388 ∧ (2:ℝ)^256*p ≤ 1/(2:ℝ)^132 :=
  tail_of_links (z:=z) (sk:=sk) m (fun c => ⟨root_fee sk c,a c⟩)
#print axioms local_tail

end
end Alias29.U2754.Images.Kept

