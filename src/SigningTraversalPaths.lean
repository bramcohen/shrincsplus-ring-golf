import SigningTraversal

/-! §§3.2, 3.7. Derive the signing cost and issued-signature fields of
`MachineEvidence` from the same instructions. A scan marks its message
HASH. Only the paid part of a visit may return with a rejection counted. -/

namespace Alias29.U2752.Signer
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp SignLoop Issued
set_option autoImplicit false

abbrev Ready := Cases → MachineState → Prop
abbrev Check (Body : Type) := Hash → PublicKey → Body → BitVec 256 → Prop

/-- Cost keeps even a checkpoint reached by inconsistent answers. -/
def possible (ready : Ready) (u : MachineState) := ∃ c, ready c u

/-- Correctness keeps the same hash and generated key, and identifies
the remaining abstract budgets with the actual counter registers. -/
def aligned (ready : Ready) (r : Registers) (slots : Nat) (h : Hash) (pk : PublicKey)
    (n k : Nat) (u : MachineState) :=
  r.left slots n k u ∧ ∃ c : Cases, c h pk ∧ ready c u

def scanCost (im : Image) (p : Plan) (r : Registers) (ready : Ready)
    (u v : MachineState) :=
  (possible ready v ∧ r.advance u v false) ∨
  Segment im (fun y => possible ready y ∧ r.advance u y true)
    v p.blocks.attempt p.ordinary.attempt

/-- A skip resumes scanning. A paid visit can issue or resume with
both counters advanced. Halts and faults are handled by the traversal. -/
def after (im : Image) (p : Plan) (r : Registers) (ready : Ready)
    (u : MachineState) (win : Success) : Cut :=
  fun c v _ _ => (ready c v ∧ r.advance u v false) ∨
    Traversal im (fun y => possible ready y ∧ r.advance u y true) win
      (fun d y _ _ => ready d y ∧ r.advance u y true) c v p.blocks.attempt p.ordinary.attempt

variable {Salt Body : Type}

def payload (s : Submission) (w : Wire s.sizes.signature Salt Body)
    (valid : Check Body) (t : Salt) (a : BitVec 256) : Success :=
  fun h pk y => ∃ b, valid h pk (w.stamp t b) a ∧
    readOutput s.sizes s.layout .sign y = w.pack (w.stamp t b)

/-- Pay for the distinguished message HASH from the scan allowance.
Its actual answer is also the digest for any issue on this visit. -/
def Scan (s : Submission) (p : Plan) (r : Registers) (ready : Ready)
    (w : Wire s.sizes.signature Salt Body) (ask : Salt → Query) (valid : Check Body)
    (c : Cases) (u : MachineState) : Prop :=
  let im := s.image .sign
  Traversal im (scanCost im p r ready u) (fun _ _ _ => False)
    (fun d x b o => ∃ t, QueryAt im (ask t) x ∧ (ask t).blocks ≤ b ∧
      ∀ a, Traversal im (scanCost im p r ready u) (payload s w valid t a)
        (after im p r ready u (payload s w valid t a))
        (answer d (ask t) a) (writeHash x a) (b - (ask t).blocks) o)
    c u p.blocks.scan p.ordinary.scan

variable {s : Submission} {p : Plan} {r : Registers} {ready : Ready}
  {w : Wire s.sizes.signature Salt Body} {ask : Salt → Query} {valid : Check Body}
  {c : Cases} {u : MachineState} {fuel slots : Nat} {sk : SecretKey} {m : Message}

theorem Scan.cost (scan : Scan s p r ready w ask valid c u) :
    Segment (s.image .sign) (scanCost (s.image .sign) p r ready u)
      u p.blocks.scan p.ordinary.scan := by
  refine Traversal.segment scan ?_
  rintro d x b o ⟨t, op, paid, tail⟩
  have fit : (hashInput x).blocks + (b - (ask t).blocks) ≤ b := by rw [op.input]; omega
  refine (Segment.hash op.op op.mode op.valid ?_).weaken fit le_rfl
  intro a
  refine (tail a).segment ?_
  rintro e y B O (⟨hy, step⟩ | attempt)
  · exact (Segment.next (.inl ⟨⟨e, hy⟩, step⟩)).weaken (Nat.zero_le _) (Nat.zero_le _)
  · refine (Segment.next (.inr (attempt.segment ?_))).weaken (Nat.zero_le _) (Nat.zero_le _)
    rintro f z _ _ ⟨hz, step⟩
    exact (Segment.next ⟨⟨f, hz⟩, step⟩).weaken (Nat.zero_le _) (Nat.zero_le _)

theorem Scan.path (scan : Scan s p r ready w ask valid c u)
    (h : Hash) (pk : PublicKey) (ok : c h pk) (fits : slots < 2^64)
    {n k : Nat} (count : r.left slots (n+1) (k+1) u) :
    Path h (s.image .sign) True (fun x => ∃ t, QueryAt (s.image .sign) (ask t) x ∧
      Path h (s.image .sign) True (fun y =>
        aligned ready r slots h pk n (k+1) y ∨ aligned ready r slots h pk n k y ∨
        Issue s w (valid h pk) t (h (ask t)) y) (writeHash x (h (ask t)))) u := by
  refine Traversal.path scan h pk ?_ (fun _ _ no => no.elim) ok
  rintro d x b o hd ⟨t, op, _, tail⟩
  refine .next ⟨t, op, ?_⟩
  refine (tail _).path h pk ?_ (fun _ halt out => .next (.inr (.inr ⟨halt, out⟩))) ⟨hd, rfl⟩
  rintro e y _ _ he (⟨hy, step⟩ | attempt)
  · exact .next (.inl ⟨Registers.decrease fits count step, e, he, hy⟩)
  · refine attempt.path h pk ?_ (fun _ halt out => .next (.inr (.inr ⟨halt, out⟩))) he
    rintro f z _ _ hf ⟨hz, step⟩
    exact .next (.inr (.inl ⟨Registers.decrease fits count step, f, hf, hz⟩))

/-- Setup and exhaustion may reject, but cannot issue. Setup starts
with every pair arising from this key, including lost-key hashes. -/
structure InputPaths (s : Submission) (p : Plan) (r : Registers) (fuel slots : Nat)
    (w : Wire s.sizes.signature Salt Body) (sk : SecretKey) (m : Message)
    (ask : Salt → Query) (valid : Check Body) (ready : Ready) : Prop where
  entry : Traversal (s.image .sign) (fun u => possible ready u ∧ r.start fuel u)
    (fun _ _ _ => False) (fun d u _ _ => ready d u ∧ r.start fuel u)
    (fun h pk => (evalWithAnswerFn h (s.run .keygen sk)).output = some pk)
    (initialState s .sign (sk,m)) p.blocks.entry p.ordinary.entry
  exit : ∀ c u, ready c u →
    ((u.getReg r.limit).toNat ≤ (u.getReg r.index).toNat ∨ slots ≤ (u.getReg r.used).toNat) →
    Traversal (s.image .sign) (fun _ => False) (fun _ _ _ => False) (fun _ _ _ _ => False)
      c u p.blocks.finish p.ordinary.finish
  step : ∀ c u, ready c u →
    (u.getReg r.index).toNat < (u.getReg r.limit).toNat → (u.getReg r.used).toNat < slots →
    Scan s p r ready w ask valid c u

theorem InputPaths.cost (paths : InputPaths s p r fuel slots w sk m ask valid ready) :
    Segment (s.image .sign) (fun u => possible ready u ∧ r.start fuel u)
      (initialState s .sign (sk,m)) p.blocks.entry p.ordinary.entry ∧
    SignLoop.Local (s.image .sign) p r slots (possible ready) := by
  refine ⟨paths.entry.segment ?_, ?_, ?_⟩
  · rintro d u _ _ ⟨hu, start⟩
    exact (Segment.next ⟨⟨d, hu⟩, start⟩).weaken (Nat.zero_le _) (Nat.zero_le _)
  · rintro u ⟨c, hu⟩ done
    exact (paths.exit c u hu done).segment fun _ _ _ _ no => no.elim
  · rintro u ⟨c, hu⟩ more room
    exact (paths.step c u hu more room).cost

theorem InputPaths.signing (paths : InputPaths s p r fuel slots w sk m ask valid ready)
    (fits : slots < 2^64) (h : Hash) (pk : PublicKey)
    (key : (evalWithAnswerFn h (s.run .keygen sk)).output = some pk) :
    Signing s w h sk m ask (valid h pk) fuel slots := by
  refine ⟨aligned ready r slots h pk, paths.entry.path h pk ?_ (fun _ _ no => no.elim) key,
    ?_, ?_⟩
  · rintro d u _ _ hd ⟨hu, scan, limit, used⟩
    exact .next ⟨by simp [Registers.left, scan, limit, used], d, hd, hu⟩
  · rintro n _ k _ endLoop u ⟨⟨a, b⟩, c, hc, hu⟩
    have finish := paths.exit c u hu (by omega)
    exact finish.path h pk (fun _ _ _ _ _ no => no.elim) (fun _ _ no => no.elim) hc
  · rintro n _ k _ u ⟨⟨a, b⟩, c, hc, hu⟩
    exact (paths.step c u hu (by omega) (by omega)).path h pk hc fits ⟨a, b⟩

def Paths (s : Submission) (p : Plan) (r : Registers) (fuel slots : Nat)
    (w : Wire s.sizes.signature Salt Body) (query : Message → Salt → Query)
    (valid : Hash → Message → PublicKey → Body → BitVec 256 → Prop) : Prop :=
  ∀ sk m, ∃ ready, InputPaths s p r fuel slots w sk m (query m) (fun h => valid h m) ready

/-- The `sign_path` and `issue` fields of `MachineEvidence`. -/
theorem Paths.fields {query : Message → Salt → Query}
    {check : Hash → Message → PublicKey → Body → BitVec 256 → Prop}
    (paths : Paths s p r fuel slots w query check) (fits : slots < 2^64) :
    Checked s p r fuel slots ∧
    ∀ h sk m pk, (evalWithAnswerFn h (s.run .keygen sk)).output = some pk →
      Signing s w h sk m (query m) (check h m pk) fuel slots := by
  constructor
  · rintro ⟨sk, m⟩
    obtain ⟨ready, run⟩ := paths sk m
    exact ⟨possible ready, run.cost⟩
  · intro h sk m pk key
    obtain ⟨_, run⟩ := paths sk m
    exact run.signing fits h pk key

#print axioms Scan.cost
#print axioms Scan.path
#print axioms InputPaths.cost
#print axioms InputPaths.signing
#print axioms Paths.fields
end Alias29.U2752.Signer
