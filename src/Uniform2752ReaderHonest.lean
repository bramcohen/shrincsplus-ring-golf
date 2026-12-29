import Uniform2752ReaderTicket

/-! Agreement of the honest and service walks through the four padding
reads and the internal issue ticket. See VacuityAudit12_2752 §3.2. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest (Programs)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
set_option exponentiation.threshold 10000
variable {sz : Sizes} {D : Type} (pg : Programs sz) (o : Message → Lookup)

/-- Only the sign component occurs in the honest walk. -/
def ticketPrograms : Programs (enlarged sz)
  | .sign => fun z => (fun v => encode (sz := sz) (o z.2,v)) <$> pg .sign z
  | _ => fun _ => pure none

variable (sk : SecretKey) (H : Hash)

theorem ticket_sign (m : Message) :
    evalWithAnswerFn H (ticketPrograms pg o .sign (sk,m)) =
      encode (sz := sz) (o m,evalWithAnswerFn H (pg .sign (sk,m))) := by
  rw [ticketPrograms, evalWithAnswerFn_map]

theorem ticket_decodes (m : Message) :
    (decode (sz := sz) (evalWithAnswerFn H (ticketPrograms pg o .sign (sk,m)))).2 =
      evalWithAnswerFn H (pg .sign (sk,m)) := by
  rw [ticket_sign, decode_encode]

theorem honest_ticket (b : BitVec 256) (z : Session sz) :
    honest (ticketPrograms pg o) sk H (session o b z) =
      session o b (honest pg sk H z) := by
  rcases z with ⟨t,es⟩
  cases t with
  | done | ask => rfl
  | sign m k =>
    simp only [honest, session, encodedTree, unpack, history, List.map_cons,
      List.cons_append, record, ticket_sign, decode_encode]

variable {o} {b : BitVec 256} {p : Service sz D} {u : Service (enlarged sz) D}
    (sp : Specializes o b p u) (back : H padding = b)
    (t : Raw sz Bool) (x : D → Label)

include sp back in
theorem Specializes.honest_suffix (i : ℕ) :
    let w := real pg sk H p t i
    real (ticketPrograms pg o) sk H u (reads padding (encodedTree t) 4) (4+i) =
      (session o b w.1, w.2) := by
  dsimp only
  unfold real
  induction i with
  | zero =>
    simp only [Compiler.walk, follow, honest, reads, Service.offer, Bool.or_false,
      session, history, pref, List.map_nil, List.nil_append, back]
  | succ i ih =>
    rw [Nat.add_succ, walk_step, walk_step pg, ih]
    unfold follow
    rw [honest_ticket, sp.offer]

include sp back in
theorem Specializes.agreement {n : ℕ}
    (ag : ∀ i ≤ n, real pg sk H p t i = (p.machine t).run x i) :
    ∀ i ≤ 4+n, real (ticketPrograms pg o) sk H u (reads padding (encodedTree t) 4) i =
      (u.machine (reads padding (encodedTree t) 4)).run x i := by
  intro i hi
  by_cases small : i < 4
  · interval_cases i <;>
      simp only [real,Compiler.walk,follow,honest,reads,PublicRun.run,PublicRun.step,
        Service.machine,Service.offer,Service.next,cached,
        Option.getD,if_true,Bool.or_false,← sp.first,back] <;> rfl
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
    rw [sp.honest_suffix pg sk H back t k, sp.synchronize t x k, ag k (by omega)]

end
end Uniform2754.Compiler.Tape.ReaderService
