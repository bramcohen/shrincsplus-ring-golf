import SignVisitLower

/-! Reduce the remaining paid visit to work before and after the first
owner menu. Only a successful triple of lower calls needs to fund
the ring and owner computation. -/
namespace Alias29.U2752.Signer.Scan.VisitData
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place)
open Uniform2754.Calls.Digest (Stage)
open Attached.Route (Request Report Ring Retry First Calls allowance height)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price menuPrice

variable {entry tree old s t u : MachineState} {h : Hash} {mark : Mark}
  {p : Place} {n b j k : Nat} {a : BitVec 256} {st : St}
  {input : ShrincsGolf.Input legacy2752.sizes .sign}


variable {limit : Nat} {post : MachineState → Prop} {loop : PaidLoop St (BitVec 256)}

def Finish (h : Hash) (entry tree old s : MachineState) (mark : Mark)
    (p : Place) (n b : Nat) (a : BitVec 256) (post : MachineState → Prop)
    (limit : Nat) :=
  ∀ d w v t i, AttachedEntry entry h old d n b a p →
    First region old d p n b h w v t → Data entry tree t mark →
    i ≤ limit → Path h s t i → Piece image h post t (limit - i)

theorem owner {d : MachineState} (start : Data entry tree old mark)
    (pay : AttachedEntry entry h old d n b a p)
    (ring : Ring region old d p n b t)
    (path : Path h s t j) (fits : j + menuPrice p ≤ limit)
    (finish : Finish h entry tree old s mark p n b a post limit) :
    Piece image h post t (limit - j) := by
  have r : Piece image h (fun u => ∃ v, First region old d p n b h t v u)
      t (menuPrice p) := by
    unfold menuPrice
    exact ring.first h (supported entry mark).bounds storage
  apply charge r (by omega)
  rintro u k ⟨v,first⟩ hk tail
  rw [Nat.sub_sub]
  exact finish d t v u (j+k) pay first (start.move first.extra) (by omega) (path.append tail)

/-- The final obligation starts after the first cold owner call. -/
def Tasks (z : MachineState) (h : Hash) (mark : Mark) (loop : PaidLoop St (BitVec 256)) :=
  ∀ n b st old, Live z h mark (inv z h mark) (n+1) (b+1) st old →
    let i := 2^25 - (n+1)
    let a := h (SaltWire.index z h i)
    let limit := loop.charge n b st a - 1
    let post := after z h mark (inv z h mark) n b (loop.visit n b st a)
    ∀ p, Digest.select mark st.1 a = some p →
    ∃ w : Work, 1 + (w.total + 3316765) ≤ loop.charge n b st a ∧
      ∀ s tree, Paying old s i a p → Data z tree old mark →
        Runs h z tree old mark p n b w ∧
        (∀ t j, j ≤ w.total + 3316765 → Path h s t j →
          (∀ l, Retry z h mark (memory z mark) n b st p l t → post t) ∧
          (∀ d, AttachedEntry z h old d n b a p → Ring region old d p n b t →
            j + menuPrice p ≤ limit)) ∧
        Finish h z tree old s mark p n b a post limit

theorem remaining (tasks : Tasks entry h mark loop) : Remaining entry h mark loop := by
  intro n b st old live i a p selected
  obtain ⟨w,price,work⟩ := tasks n b st old live p selected
  refine ⟨w.budget,by rw [w.price]; exact price,?_⟩
  intro s tree pay start
  obtain ⟨runs,exits,finish⟩ := work s tree pay start
  refine ⟨runs.bodies,?_⟩
  intro t j le path
  rw [w.price] at le
  obtain ⟨retry,fits⟩ := exits t j le path
  exact ⟨retry,fun d hit ring _ => owner start hit ring path (fits d hit ring) finish⟩

theorem cost_of_tasks {Out : Type} {T : Tariff}
    {visit : SaltWire.Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    {blocks : Nat}
    (sk : SecretKey) (m : Message) (h : Hash) (fee : T.skip = 1)
    (treeRun : let z := initialState legacy2752 .sign (sk,m)
            ∀ u, Entry.Invocation sk m z u →
              Piece image h (fun t => t.pc = 0x1010 ∧ (t.getReg .x10 ≠ 0 → Chosen z mark t))
                u blocks)
    (fits : blocks + 1 ≤ T.setup)
    (tasks : let z := initialState legacy2752 .sign (sk,m)
            Tasks z h mark (bridge2 T mark visit m z (SaltWire.hide z h))) :
    let z := initialState legacy2752 .sign (sk,m)
    (evalWithAnswerFn h (legacy2752.run .sign (sk,m))).compressions ≤
      PaidSign.count z h (2^25) 26 (bridge2 T mark visit m z (SaltWire.hide z h)) :=
  cost sk m h fee treeRun fits (paid (input := (sk,m)) (remaining tasks))

#print axioms owner
#print axioms remaining
#print axioms cost_of_tasks
end Alias29.U2752.Signer.Scan.VisitData
