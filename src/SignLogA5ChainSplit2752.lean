import SignLogA5ProbePair2752
import MenuChainRun2752

/-! Decompose old-image paths at their unique ECALL and pin its actual input.
See SignLogA5MenuChain2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (query_word)
open Signer.MenuChain (Path Triple query packet Prepared)
open Uniform2752.Digest (Place)
open Issue (ownerStop Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {s t u : MachineState} {n b c m d : ℕ} {q : Hash} {p : Place}

private theorem ordinary (a : Path q s n b c t) (none : b = 0) :
    Steps Signer.image s n c t := by
  induction a with
  | steps run => exact run
  | request => contradiction
  | trans l r ih jh => exact (ih (by omega)).trans (jh (by omega))

def Single (q : Hash) (s t : MachineState) (n : ℕ) :=
  ∃ w i j a b, Steps Signer.image s i a w ∧
    fetch Signer.image w = some (.base .ECALL) ∧ w.getReg .x5 = 0 ∧
    hashArgumentsValid w = true ∧
    Steps Signer.image (writeHash w (q (hashInput w))) j b t ∧ n = i+1+j

theorem single (a : Path q s n b c t) (one : b = 1) : Single q s t n := by
  induction a with
  | steps => contradiction
  | request op mode valid _ => exact ⟨_,0,0,0,0,.refl _,op,mode,valid,.refl _,rfl⟩
  | @trans s u t i j l r a b first last ih jh =>
    by_cases e : l = 0
    · obtain ⟨w,x,y,f,g,before,op,mode,valid,after,eq⟩ := jh (by omega)
      exact ⟨w,i+x,y,a+f,g,(ordinary first e).trans before,op,mode,valid,after,by omega⟩
    · obtain ⟨w,x,y,f,g,before,op,mode,valid,after,eq⟩ := ih (by omega)
      exact ⟨w,x,y+j,f,g+b,before,op,mode,valid,after.trans (ordinary last (by omega)),by omega⟩

theorem sameCall (l : Steps Signer.image s n c t) (r : Steps Signer.image s m d u)
    (a : fetch Signer.image t = some (.base .ECALL))
    (b : fetch Signer.image u = some (.base .ECALL)) : t = u ∧ n = m := by
  induction l generalizing u m d with
  | refl =>
    cases r with
    | refl => exact ⟨rfl,rfl⟩
    | step op st => exact absurd (Option.some.inj (op.symm.trans a)) (ordinaryStep_ne_ecall st)
  | step op st tail ih =>
    cases r with
    | refl => exact absurd (Option.some.inj (op.symm.trans b)) (ordinaryStep_ne_ecall st)
    | step op' st' rest =>
      cases Option.some.inj (op.symm.trans op')
      cases Option.some.inj (st.symm.trans st')
      obtain ⟨eq,len⟩ := ih rest a b
      exact ⟨eq,congrArg Nat.succ len⟩

def Header (p : Place) (hdr : Word) := hdr.toNat = 256 * Packets.pos p + 231

theorem header (a : OfferAt p s) : Header p (Signer.MenuMiss.header s) := by
  have bound := Packets.pos_lt p
  rw [Header,Signer.MenuMiss.header,BitVec.toNat_or,BitVec.toNat_shiftLeft,a.pos,
    Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]
  change (Packets.pos p * 2^8 ||| 231) = _
  rw [← Nat.shiftLeft_eq,← Nat.shiftLeft_add_eq_or_of_lt (show 231 < 2^8 by decide)]
  rw [Nat.shiftLeft_eq]
  omega

theorem allowed {hdr tag : Word} {x y : Triple} (h : Header p hdr) :
    permitted (.leaf p) (query hdr tag x y) := by
  unfold Header at h
  apply Packets.ring_permitted p rfl
  all_goals
    rw [Packets.w0,query,query_word 1 le_rfl _ (by decide),packet]
    omega

def blocks : Walk.Blocks := [(28712,Signer.MenuChain.code)]

theorem oldCode : Walk.Placed Signer.image blocks := ⟨Signer.MenuChain.code_at,trivial⟩
theorem newCode : Walk.Placed image blocks :=
  ⟨CodeAt.of_take (by decide) (by decide) (by decide) rfl,trivial⟩

/- NonceMixedChain2752. Keep the actual trace rather than existentially
closing the list until the insertion is charged. -/
def Listed (p : Place) (q : Hash) (s t : MachineState) (n : ℕ) (xs : List Query) :=
  Prefix image q ownerStop s t n ∧ TracePrefix q ownerStop s t n xs ∧
    ∀ a ∈ xs, permitted (.leaf p) a

theorem Listed.trans {xs ys : List Query} (l : Listed p q s u n xs)
    (r : Listed p q u t m ys) : Listed p q s t (n+m) (xs ++ ys) :=
  ⟨l.1.trans r.1,l.2.1.trans r.2.1,fun a h => (List.mem_append.mp h).elim (l.2.2 a) (r.2.2 a)⟩

theorem Listed.goodPath {xs : List Query} (l : Listed p q s t n xs) :
    good q ownerStop (.leaf p) s t n := ⟨l.1,xs,l.2⟩

theorem quiet (p : Place) (q : Hash) (run : Steps Signer.image s n c t)
    (check : Walk.ownerCheck blocks m s.pc) (le : n ≤ m)
    (out : ¬ Direct.inside Issue.OwnerExit.windows t.pc) :
    Listed p q s t n [] := by
  have steps := Walk.ownerSteps oldCode newCode check run le
  have dry := drySteps (Issue.OwnerExit.stopped q steps out) steps
  exact ⟨dry.1,dry.2,by simp⟩

theorem replay {hdr tag : Word} {x y : Triple} {k : ℕ}
    (a : Path q s n 1 c t) (prep : Steps Signer.image s m d u)
    (op : fetch Signer.image u = some (.base .ECALL))
    (op' : fetch image u = some (.base .ECALL)) (packet : Prepared s u hdr tag x y)
    (h : Header p hdr) (start : Walk.ownerCheck blocks m s.pc)
    (stop : ¬ Direct.inside Issue.OwnerExit.windows u.pc) (go : ¬ ownerStop u)
    (len : n = m+1+k) (post : Walk.ownerCheck blocks k (u.pc+4))
    (out : ¬ Direct.inside Issue.OwnerExit.windows t.pc) :
    Listed p q s t n [query hdr tag x y] := by
  obtain ⟨w,i,j,f,g,before,old,mode,valid,after,eq⟩ := single a rfl
  obtain ⟨same,count⟩ := sameCall before prep old op
  subst w i
  have key : permitted (.leaf p) (hashInput u) := by rw [packet.input]; exact allowed h
  have pre := quiet p q before start le_rfl stop
  have last := quiet p q after (m := k) post (by omega) out
  have call : Listed p q u (writeHash u (q (hashInput u))) 1 [hashInput u] :=
    ⟨Prefix.hash go op' mode valid,TracePrefix.hash go op' mode valid,by simpa using key⟩
  have path := (pre.trans call).trans last
  rw [eq,← packet.input]
  exact path

#print axioms single
#print axioms sameCall
#print axioms header
#print axioms allowed
#print axioms oldCode
#print axioms newCode
#print axioms Listed.trans
#print axioms Listed.goodPath
#print axioms quiet
#print axioms replay
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Chain
