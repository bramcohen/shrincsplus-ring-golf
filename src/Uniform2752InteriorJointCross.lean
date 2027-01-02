import Uniform2752InteriorJointEnds
import Uniform2752InteriorJointGather
import Uniform2752InteriorBandEntryRow

/-! JointCross2752. Left and right maxima need not come from the same state. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
open Uniform2752InteriorBandValue Uniform2752InteriorBandMatrix Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

abbrev Needs := ℕ → ℕ → ℕ → ℕ → ℕ → Bool → Finset Pair
def Populated (N : Needs) : Prop := ∀ b f d n h m, (N b f d n h m).Nonempty

def Cross (S : Finset Pair) (a : Allowance) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, Fits ⟨p.left,q.right⟩ a

def peak (S : Finset Pair) (ne : S.Nonempty) : Pair :=
  ⟨S.sup' ne Pair.left, S.sup' ne Pair.right⟩

theorem belowPeak {S : Finset Pair} (ne : S.Nonempty) {p : Pair} (hp : p ∈ S) :
    p.Below (peak S ne) :=
  ⟨le_sup' Pair.left hp, le_sup' Pair.right hp⟩

theorem fitsBelow {p q : Pair} {a : Allowance} (le : p.Below q) (h : Fits q a) :
    Fits p a :=
  ⟨le.1.trans h.left, le.2.trans h.right, (add_le_add le.1 le.2).trans h.total⟩

theorem cross_iff (S : Finset Pair) (ne : S.Nonempty) (a : Allowance) :
    Cross S a ↔ Fits (peak S ne) a := by
  constructor
  · intro h
    obtain ⟨p,hp,ep⟩ := exists_mem_eq_sup' ne Pair.left
    obtain ⟨q,hq,eq⟩ := exists_mem_eq_sup' ne Pair.right
    rw [peak,ep,eq]
    exact h p hp q hq
  · intro h p hp q hq
    exact fitsBelow ⟨(belowPeak ne hp).1, (belowPeak ne hq).2⟩ h

theorem common_iff (S : Finset Pair) (ne : S.Nonempty) (a : Allowance) :
    (∃ u : Pair, Fits u a ∧ ∀ p ∈ S, p.Below u) ↔ Cross S a := by
  constructor
  · rintro ⟨u,fit,dom⟩ p hp q hq
    exact fitsBelow ⟨(dom p hp).1,(dom q hq).2⟩ fit
  · intro h
    exact ⟨peak S ne,(cross_iff S ne a).mp h,fun _ hp => belowPeak ne hp⟩

def envelope (N : Needs) (live : Populated N) : PhysicalRow :=
  fun b f d n h m => peak (N b f d n h m) (live b f d n h m)

def rawFee (den h : ℕ) (m : Bool) (M : MatIn) (n : ℕ) : Allowance :=
  if n < Gather.size M ∧ h ≤ M.l then fees den h m (Gather.parts mk M n) else ⟨0,0,0⟩

def RawPaid (c : Case) (a : Data) (N : Needs) : Prop :=
  ∀ b < 11, ∀ x ∈ a.flags b, ∀ p ∈ (0,x.plain)::(flagSrc c b x).locals,
    ∀ n h m, Cross (N b x.f p.1 n h m) (rawFee a.den h m p.2 n)

theorem entryPaid (k : Fin 3) (q : ℕ) (c : Case) (a : Data) (N : Needs)
    (live : Populated N) (paid : RawPaid c a N) :
    EntryFit a.den (inputs k q c a).blocks (envelope N live) := by
  intro i B hb fi hf p hp n h m
  have atB : (inputs k q c a).blocks[i]? = some B := hb
  have hi : i < 11 := by
    have e := (List.getElem?_eq_some_iff.mp atB).choose
    simpa [inputs] using e
  rw [atBlock k q c a i hi] at atB
  have eq := Option.some.inj atB
  subst B
  let b := 10-i
  simp only [matrixBlock,toBlock,block] at hf
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  have each (z : ℕ × MatIn) (hz : z ∈ (0,x.plain)::(flagSrc c b x).locals) :
      Fits (envelope N live b x.f z.1 n h m)
        (fees a.den h m ((matrix mk z.2).getD n [])) := by
    rw [Gather.matrixFees]
    exact (cross_iff _ (live b x.f z.1 n h m) _).mp
      (paid b (by unfold b; omega) x hx z hz n h m)
  change p ∈ (0, matrix mk x.plain) ::
    (flagSrc c b x).locals.map (fun z => (z.1, matrix mk z.2)) at hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact each (0,x.plain) (List.mem_cons_self ..)
  · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    exact each z (List.mem_cons_of_mem _ hz)

#print axioms belowPeak
#print axioms fitsBelow
#print axioms cross_iff
#print axioms common_iff
#print axioms entryPaid
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Dated
