import SignLogA5DescriptorMoves2752

/-! See SignLogA5Descriptors2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height framePtr Lazy)
open Stores.Owner.Heap (Inventory PairedInventory Update bump beginAt endAt limitAt Drawn)
open Cache (Slot Paired addrOf)
open Signer.OwnerTip (w read small)
open WordMem
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

open Uniform2752.Digest (Place)
open Attached.Route (height)
open Stores.Owner.LogRows (JoinHeaders OffCursor)
open Stores.Owner.Heap (width)
open TopSeek (word)

variable {h : Height} {s t u v : MachineState} {j i k n : ℕ} {p : Place}

open Reload
open Alias29.U2752.LogHeads.Scan (scratch)
open Alias29.U2752.LogCap.OwnerPass (slots credit)
variable {A c : ℕ → ℕ} {L : Finset (Slot h)} {l r : MachineState} {x : Paid}
  {xs ys : List Word} {q : Word}

abbrev MenuRelation := Height → MachineState → MachineState → Prop

class MenuMoves (D : MenuRelation) : Prop where
  move : ∀ {h s t u v}, D h s t → KeptCopy s u → KeptCopy t v → D h u v

instance menuDataMoves : MenuMoves MenuData := ⟨fun d l r => d.move l r⟩

structure ContextFor (D : MenuRelation) (h : Height) (p : Place) (s t : MachineState) : Prop where
  desc : Descriptors h p s t
  data : D h s t

abbrev Context := ContextFor MenuData

theorem copyOff (f : OffCursor s u) : KeptCopy s u := by
  refine ⟨(cursorStable f).quiet.low,?_⟩
  intro z lo hi
  apply f
  rintro rfl
  exact absurd hi (by decide)

theorem copyAnswer (f : answered x h s u) : KeptCopy s (reload h u) := by
  unfold answered at f
  have keep := callbackCopy f.frame
  exact ⟨fun z hz => keep.inputs z hz,fun z lo hi => keep.labels z lo hi⟩

section
variable {D : MenuRelation} [MenuMoves D]

theorem ContextFor.off (d : ContextFor D h p s t) (f : OffCursor s u) (g : OffCursor t v) :
    ContextFor D h p u v :=
  ⟨d.desc.move (.off h f) (.off h g),MenuMoves.move d.data (copyOff f) (copyOff g)⟩

theorem ContextFor.reach (d : ContextFor D h x.p l r) (path : Reach x h c q l r ys s t xs) :
    ContextFor D h x.p s t := by
  induction path with
  | start => exact d
  | next before st scan left right gl gr ih =>
    obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
    have step := ih.off f g
    exact ⟨step.desc.move (.callback left gl) (.callback right gr),
      MenuMoves.move step.data (copyAnswer left) (copyAnswer right)⟩

theorem ContextFor.empty {i j : MachineState} (d : ContextFor D h x.p s t)
    (st : BucketState h c s t [] q) (scan : RootScan x.h x.p h c s t u v [] q)
    (moved : Moved h c u v i j) : ContextFor D h x.p i j := by
  obtain ⟨f,g⟩ := scan.out.off st.left.caller.scan.root
  have node : u.getReg .x4 = 0x101040 :=
    (scan.out.left.regs .x4 (by unfold scratch; decide)).trans st.left.caller.scan.root
  have node' : v.getReg .x4 = 0x101040 :=
    (scan.out.right.regs .x4 (by unfold scratch; decide)).trans st.right.caller.scan.root
  exact (d.off f g).off (advanced node moved.left).1 (advanced node' moved.right).1

end

theorem bucketContext {P : MachineState → MachineState → Prop} {a b e w y z : MachineState} {target B : ℕ}
    (f : Front x e w target y z a b) (launch : Launch x e w) (init : nextBank .ht0 x.v)
    (eq : h = height x.p) (room : 84845 ≤ B) (held : Held a b l r)
    (st : BucketState h c l r ys q) (live : Evidence A c L l r ys)
    (ctx : Context h x.p l r)
    (post : OnHit P x h c q a b l r ys)
    (empty : ∀ {s t u v i j}, Reach x h c q l r ys s t [] →
      BucketState h c s t [] q → RootScan x.h x.p h c s t u v [] q →
      Moved h c u v i j → Held a b i j → Sound A c L i j → Context h x.p i j →
      pairBudgetFor P x.h x.p i j (B+40*slots i+credit i) (B+40*slots i+credit j)) :
    pairBudgetFor P x.h x.p l r (B+18+40*slots l+credit l) (B+18+40*slots l+credit r) := by
  apply bucketReads f launch init eq room held st live post
  intro s t u v i j path now scan moved keep sound
  exact empty path now scan moved keep sound ((ctx.reach path).empty now scan moved)

#print axioms copyOff
#print axioms copyAnswer
#print axioms menuDataMoves
#print axioms ContextFor.off
#print axioms ContextFor.reach
#print axioms ContextFor.empty
#print axioms bucketContext
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
