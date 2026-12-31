import Uniform2754ChainCompactFullWidened
import Uniform2754SmallCharge
import Uniform2754SmallReuse
import Uniform2754ChainTerminal
import Uniform2754ChainCompactFullPrepared
import Uniform2754ChainCompactFullCanonical
namespace Uniform2754.Small.Panel
open ChainCompact ChainCompact.Full Short2755.Primary.RootGame.Alias29.Paths
set_option maxHeartbeats 1700000
set_option maxRecDepth 23000
set_option exponentiation.threshold 220000
def common (db : Prepared.Directory) (p : Page.Store) (q u b k x y m r : ℕ) (high : Bool) :=
 Widen.fast (Canonical.run p q b k x y m high (db (Packed.shape u b) k r m))
def jointRole (db : Prepared.Directory) (blob : Blob) (p : Page.Store)
    (q u b k x y h t l r : ℕ) (high : Bool) :=
 if b=10 then Batch.termRole blob p q u ⟨k,x,y,h,0⟩ t l r false
 else canon (t+l) fun m => common db p q u b k x y m r high
theorem joint_eq (db : Prepared.Directory) (blob : Blob) (p : Page.Store)
    (q u b : ℕ) (s : Mix.State) (t l r : ℕ) (high : Bool)
    (hk : s.k+t+l ≤ 8) (hm : t+l ≤ 4) (good : Prepared.Good blob db) :
    jointRole db blob p q u b s.k s.x s.y s.h t l r high =
      Full.Vector.pack (fun i => Batch.fastRole blob p q u b s i t l r high) := by
  by_cases z : b=10
  · subst b
    rw [jointRole,if_pos rfl]
    refine (Batch.termRole_eq blob p q u ⟨s.k,s.x,s.y,s.h,0⟩ t l r false hk hm).trans ?_
    apply congrArg Full.Vector.pack
    funext i
    rw [Batch.fastRole,if_pos rfl]
    simp only [Full.role,Mix.next,if_true]
  · have e : jointRole db blob p q u b s.k s.x s.y s.h t l r high =
        Prepared.vector db blob p q u b s t l r high := by
      simp only [jointRole,Prepared.vector,z,if_false,canon_eq,common,Canonical.run_eq]
    exact e.trans ((Prepared.eq _ _ _ _ _ _ _ _ _ _ _ good).trans
      (Full.Vector.vector_eq _ _ _ _ _ _ _ _ _ _ hk hm))
def fastEngine (db : Prepared.Directory) (blob : Blob) (p : Page.Store) (q u b k x y h : ℕ) : Engine :=
 fun t l => canon l fun a => canon t fun d => fun boost high =>
  Full.Vector.choose (fun r => jointRole db blob p q u b k x y h d a r high) a boost
theorem fastGood (db : Prepared.Directory) (blob : Blob) (p : Page.Store)
  (q u b : ℕ) (s : Mix.State) (good : Prepared.Good blob db) :
  Good (fastEngine db blob p q u b s.k s.x s.y s.h) blob p q u b s := by
 intro t l boost high hk hm
 unfold fastEngine
 rw [canon_eq,canon_eq]
 exact Full.Vector.choose_eq (fun r => jointRole db blob p q u b s.k s.x s.y s.h t l r high)
  (fun r i => Batch.fastRole blob p q u b s i t l r high) l boost
  (fun r => joint_eq db blob p q u b s t l r high hk hm good)
  (fun r => Full.Vector.fast_lt blob p q u b s t l r high hk)
#print axioms fastGood
end Uniform2754.Small.Panel
