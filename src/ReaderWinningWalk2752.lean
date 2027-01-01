import ReaderWinningPad2752
import Uniform2754TransportBottomDriverUnderExact
import Uniform2754TransportBottomDriverTerminal

/-! Real walk to the winning replay. See ReaderWinningWalk2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open _root_.Alias29.U2752 (size images2752)
open _root_.Alias29.U2752.Verifier.Reference (Decoded accepted_iff)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins coin)
open Uniform2752.Reader.Program (queryList queryList_cons queryList_bind queryList_pure)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 22000
noncomputable section
variable {pg : Programs size} {sk : SecretKey} {h : Hash} {pk : PublicKey}
  {es ev : History size} {log : SigningLog size}
open Uniform2754.Compiler.Tape.ReaderService (reads pad unpack priced)
open Short2755.Primary.RootGame.Alias29.External.Projection (execute)
variable {ys : History size} {j : Query} {B d N : ℕ}

variable {D : Type}

theorem won_walk (p : Service size D) (tp : Coins) (adv : Adversary size)
    (same : ∀ x, pg .verify x = machinePrograms images2752 .verify x)
    (win : (Raw.eval h pg sk (compile pg adv tp pk)).1 = true)
    (pay : PaidIssues pg sk h B (events pg sk h (compile pg adv tp pk)))
    (room : d + (Raw.eval h pg sk (compile pg adv tp pk)).2.1 ≤ N)
    (agree : (real pg sk h p
      (reads j (unpack (us := size) id (pad j B (compile pg adv tp pk))) d) N).1.2 = es) :
    Won pg sk h pk es := by
  let t := compile pg adv tp pk
  let u := reads j (pad j B t) d
  obtain ⟨pre,short⟩ := padded j t pay
  obtain ⟨post,len⟩ := extra_reads pg sk h j (pad j B t) d
  have enough : (events pg sk h u).length ≤ N :=
    len.trans_le ((Nat.add_le_add_left short d).trans room)
  have hist : (events pg sk h u).reverse = es := by
    rw [unpack_id] at agree
    change (walk pg sk h p ((u,[]),fun _ => false) N).1.2 = es at agree
    rw [walk_done pg sk h p u [] (fun _ => false) N enough,List.append_nil] at agree
    exact agree
  have keep : Preserves (events pg sk h t) es := hist ▸ (pre.trans post).reverse
  exact won_compile tp adv same win keep.issues (fun _ hq => keep.subset hq)

theorem won_priced (p : Service size D) (tp : Coins) (adv : Adversary size) (Q : ℕ)
    (same : ∀ x, pg .verify x = machinePrograms images2752 .verify x)
    (kg : evalWithAnswerFn h (pg .keygen sk) = some pk)
    (floor : 3 ≤ calls h (pg .keygen sk))
    (low : ∀ m, 1 ≤ calls h (pg .sign (sk,m)))
    (win : let r := execute h tp (count (after pg sk adv) 0) 0
           r.1 = true ∧ r.2 ≤ Q)
    (pay : PaidIssues pg sk h 3115008
      (events pg sk h (compile pg (underCap adv (Q-2)) tp pk)))
    (room : 4 + Q ≤ calls h (pg .keygen sk) + N)
    (agree : (real pg sk h p (priced j id pg adv tp pk (Q-2)) N).1.2 = es) :
    Won pg sk h pk es := by
  have capped : let r := execute h tp (count (after pg sk (underCap adv (Q-2))) 0) 0
                r.1 = true ∧ r.2 ≤ Q := by
    rw [under_exact pg h tp sk adv pk Q kg floor low win]
    exact win
  rw [compile_eq pg h tp sk (underCap adv (Q-2)) pk kg] at capped
  dsimp only at capped
  exact won_walk (j := j) (d := 4) (N := N) p tp (underCap adv (Q-2))
    same capped.1 pay (by omega) agree

#print axioms won_walk
#print axioms won_priced
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
