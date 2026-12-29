/-! The local time and reserve accounting of docs/reduction/SignLogCapChildInsert2752.md,
section "Local time and reserve". Pure arithmetic: the potential Φ, its drop across one
child extension plus the root insertion and sweep, and the initial values at H = 4, 5, 6.

The machine facts that feed it (at most 800 instructions per new record, 2000 per tip,
4 per partner test, 7 per twin probe, 12332 for the root insertion and sweep) are proved
where the executions are; this module only adds them up. -/

namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
set_option autoImplicit false

/-- Capacities by depth 1..H, from the note's table. -/
def caps : Nat → List Nat
  | 4 => [12250, 2640, 1250, 616]
  | 5 => [12250, 2640, 1250, 162, 274]
  | 6 => [12250, 2640, 1250, 162, 77, 211]
  | _ => []

/-- Moduli by depth 1..H. -/
def mods : Nat → List Nat
  | 4 => [128, 512, 512, 256]
  | 5 => [128, 512, 512, 16, 256]
  | 6 => [128, 512, 512, 16, 16, 256]
  | _ => []

/-- `Σ_{d ≥ d0} 2^(d+e) · f C_d` over a depth list whose head is depth `d`. -/
def depthSum (f : Nat → Nat) (e : Nat) : Nat → List Nat → Nat
  | _, [] => 0
  | d, c :: cs => 2^(d+e) * f c + depthSum f e (d+1) cs

/-- Remaining slot capacity over all nonroot frames: Σ 2^d C_d. -/
def slotsF (H : Nat) : Nat := depthSum id 0 1 (caps H)

/-- The tip portion of `slotsF`: 2^H C_H. -/
def tipsL (H : Nat) : Nat := 2^H * (caps H).getLast?.getD 0

/-- Partner tests still to make, initially: Σ_{d ≥ 2} 2^(d-1) C_d². -/
def testsQ (H : Nat) : Nat := depthSum (fun c => c*c) 0 1 ((caps H).drop 1)

/-- Twin probes still to make, initially: Σ_{d ≥ 2} 2^(d-1) C_d (C_d - 1). -/
def probesT (H : Nat) : Nat := depthSum (fun c => c*(c-1)) 0 1 ((caps H).drop 1)

/-- The potential state: root draws made, then the four remainders. -/
structure Pot where
  k : Nat
  F : Nat
  L : Nat
  Q : Nat
  T : Nat

/-- Φ = 12332(24500−k) + 800F + 2000L + 4Q + 7T. -/
def Pot.phi (x : Pot) : Nat := 12332*(24500-x.k) + 800*x.F + 2000*x.L + 4*x.Q + 7*x.T

def initial (H : Nat) : Pot := ⟨0, slotsF H, tipsL H, testsQ H, probesT H⟩

/-- One child extension followed by the root insertion and sweep. `N` new records, `tips`
of them at tips, `tests` partner tests and `probes` twin probes; the root index moves on
by one. If the extension's own instructions are within the per-item allowances, then
reaching insertPC plus the 12332 for insertion and sweep plus the new reserve is within
the old reserve. -/
theorem Pot.step (x y : Pot) (N tips tests probes n : Nat)
    (small : x.k < 24500) (next : y.k = x.k+1)
    (slots : y.F + N = x.F) (tip : y.L + tips = x.L)
    (partner : y.Q + tests = x.Q) (twin : y.T + probes = x.T)
    (work : n ≤ 800*N + 2000*tips + 4*tests + 7*probes) :
    n + 12332 + y.phi ≤ x.phi := by
  unfold Pot.phi
  omega

/-- The same bound in the form the arrival uses: if `i` instructions were spent before
and `i + x.phi ≤ m`, the extension leaves `i + n + 12332 + y.phi ≤ m`. -/
theorem Pot.within (x y : Pot) (N tips tests probes n i m : Nat)
    (small : x.k < 24500) (next : y.k = x.k+1)
    (slots : y.F + N = x.F) (tip : y.L + tips = x.L)
    (partner : y.Q + tests = x.Q) (twin : y.T + probes = x.T)
    (work : n ≤ 800*N + 2000*tips + 4*tests + 7*probes) (budget : i + x.phi ≤ m) :
    i + n + 12332 + y.phi ≤ m := by
  have := Pot.step x y N tips tests probes n small next slots tip partner twin work
  omega

/-- The 12332 is 2571 for insertion and return plus 9761 for the sweep,
and 9761 = 15 + 38·256 + 18. -/
theorem sweep_split : 12332 = 2571 + (15 + 38*256 + 18) := by decide

theorem table4 : slotsF 4 = 54916 ∧ tipsL 4 = 9856 ∧ testsQ 4 = 23224848 ∧
    probesT 4 = 23209640 ∧ (initial 4).phi = 621145672 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem table5 : slotsF 5 = 56420 ∧ tipsL 5 = 8768 ∧ testsQ 5 = 21600368 ∧
    probesT 5 = 21584408 ∧ (initial 5).phi = 602298328 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem table6 : slotsF 6 = 63620 ∧ tipsL 6 = 13504 ∧ testsQ 6 = 21918688 ∧
    probesT 6 = 21899128 ∧ (initial 6).phi = 621006648 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The room left in the 700000000 budget at each height. -/
theorem room : (initial 4).phi + 78854328 = 700000000 ∧
    (initial 5).phi + 97701672 = 700000000 ∧
    (initial 6).phi + 78993352 = 700000000 := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

/-- Frame storage stays below 0x800000: A₂ = 0x104000 plus 72 bytes per slot of total
capacity. -/
theorem storage_end : 0x104000 + 72 * slotsF 4 < 0x800000 ∧
    0x104000 + 72 * slotsF 5 < 0x800000 ∧ 0x104000 + 72 * slotsF 6 < 0x800000 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

#print axioms Pot.step
#print axioms Pot.within
#print axioms table4
#print axioms table5
#print axioms table6
#print axioms room
#print axioms storage_end

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
