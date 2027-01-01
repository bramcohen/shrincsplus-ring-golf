import SignLogRowCarry2752

namespace Uniform2752.GiveUp.LogRows
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.SignRows (Stages Within within_agree)
open Uniform2752.Digest (Place)
open Phys (ReplayFacts liftD)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
attribute [local irreducible] seed stream message

variable {D : Finset Query} {O Out X : Type} {s : MachineState}
  {S : Salt → BitVec 256 → Stages O Out}
  {visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
  {h : Hash}

theorem within_calls {L : Set Query} (prog : OracleComp HashSpec X)
    (trace : Within L h prog) : ∀ q ∈ Asked.calls h prog, q ∈ L := by
  induction prog using OracleComp.inductionOn with
  | pure a => simp
  | query_bind q k ih =>
    obtain ⟨hq,tail⟩ := (show q ∈ L ∧ Within L h (k (h q)) from trace)
    intro v hv
    change v ∈ q :: Asked.calls h (k (h q)) at hv
    rcases List.mem_cons.mp hv with eq | rest
    · exact eq.symm ▸ hq
    · exact ih (h q) tail v rest

theorem actual_calls {L : Set D} (prog : OracleComp HashSpec X)
    (nomsg : ∀ d ∈ L, d.val ∉ Set.range (message s))
    (loc : ∀ x : RetryPrefix.Env D (2^25), Within (liftD L) (RetryPrefix.table s x) prog)
    (h : Hash) : ∀ q ∈ Asked.calls h prog, q ∈ liftD L := by
  let x : RetryPrefix.Env D (2^25) := (fun d => h d.val,fun _ => 0)
  have agree : ∀ q ∈ liftD L, RetryPrefix.table s x q = h q := by
    rintro q ⟨hq,hl⟩
    rw [(table_visible (s := s) (by decide) 0 x).outside q (nomsg _ hl)]
    simp [extend,hq,x]
  exact within_calls prog (within_agree agree prog (loc x)).2

theorem earlier_of_replay (r : ReplayFacts s visit S (C s D) (R D))
    (i : Fin 4) (p : Place)
    (sa : Salt) (a : BitVec 256) (h : Hash) : Earlier D i p (S sa a) h := by
  have misses {k : ℕ} (hi : i.val < k) {d : D} (mem : d ∈ R D k p) :
      d ∉ R D i.val p := by
    intro hit
    exact hi.ne (regionsApart D _ _ _ _ _ hit mem).1
  have convert {q : Query} {L : Set D} (mem : q ∈ liftD L)
      (away : ∀ d ∈ L, d ∉ R D i.val p) : outside D i p q := by
    obtain ⟨hq,hl⟩ := mem
    intro j eq
    subst q
    exact away ⟨j.val.val,hq⟩ hl j.property
  have commonOff := Set.disjoint_left.mp (common (D := D) s i.val p).symm
  constructor
  · intro hi q call
    apply convert (actual_calls _ (L := C s D ∪ R D 3 p)
      (fun d hd => hd.elim (r.noMsgC d) (r.noMsgR _ _ d))
      (fun x => r.loc3 x sa a p) h q call)
    exact fun d hd => hd.elim (fun hx => commonOff hx) (misses hi)
  · intro hi q call
    apply convert (actual_calls _ (L := C s D ∪ R D 3 p ∪ R D 2 p)
      (fun d hd => hd.elim (fun z => z.elim (r.noMsgC d) (r.noMsgR _ _ d)) (r.noMsgR _ _ d))
      (fun x => r.loc2 x sa a p _) h q call)
    rintro d ((hc | ht) | hm)
    · exact commonOff hc
    · exact misses (by omega) ht
    · exact misses hi hm
  · intro hi q call
    apply convert (actual_calls _ (L := C s D ∪ R D 3 p ∪ R D 2 p ∪ R D 1 p)
      (by
        rintro d (((hc | ht) | hm) | hb)
        · exact r.noMsgC d hc
        · exact r.noMsgR 3 p d ht
        · exact r.noMsgR 2 p d hm
        · exact r.noMsgR 1 p d hb)
      (fun x => r.loc1 x sa a p _) h q call)
    rintro d (((hc | ht) | hm) | hb)
    · exact commonOff hc
    · exact misses (by omega) ht
    · exact misses (by omega) hm
    · exact misses hi hb

end
end Uniform2752.GiveUp.LogRows
