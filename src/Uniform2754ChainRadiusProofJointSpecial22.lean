import Uniform2754ChainRadiusProofJointPropose22
namespace RadiusMini.Propose
set_option maxHeartbeats 150000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 300000
namespace Specials0
def v4 (L B n : Nat) := if n=0 then 66560+384*B+(137216+1024*B)*B^(L+1) else 66560+384*B+(137216+1024*B)*B^(L+1)
def v12 (L B n : Nat) := if n=0 then 33792+192*B+(135168+768*B)*B^(L+1) else 33792+192*B+(135168+768*B)*B^(L+1)
def v28 (L B n : Nat) := if n=0 then 17408+96*B+(69632+384*B)*B^(L+1) else 17408+96*B+(69632+384*B)*B^(L+1)
def v60 (L B n : Nat) := if n=0 then 9216+48*B+(36864+192*B)*B^(L+1) else 9216+48*B+(36864+192*B)*B^(L+1)
def v124 (L B n : Nat) := if n=0 then 5120+24*B+(12288+64*B)*B^(L+1) else 5120+24*B+(12288+64*B)*B^(L+1)
def v252 (L B n : Nat) := if n=0 then 3072+12*B+(0+0*B)*B^(L+1) else 3072+12*B+(0+0*B)*B^(L+1)
def v508 (L B n : Nat) := if n=0 then 1024+2*B+(0+0*B)*B^(L+1) else 1024+2*B+(0+0*B)*B^(L+1)
def schedule (L B : Nat) : Array Op := #[
  ⟨4,0x0,v4 L B⟩,
  ⟨12,0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555000000,v12 L B⟩,
  ⟨28,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa6aaaaaaaaaaaa96aaaaaaaaaaaa55aaaaaaaaaaa95556aaaaaaaa000000000,v28 L B⟩,
  ⟨60,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa6aaaaaaaaaaaaaaaaaaaaaaaaaaa80000000000,v60 L B⟩,
  ⟨124,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000000,v124 L B⟩,
  ⟨252,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000000000,v252 L B⟩,
  ⟨508,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000,v508 L B⟩]
end Specials0
namespace Specials1
def v4 (L B n : Nat) := if n=0 then 66560+384*B+(137216+1024*B)*B^(L+1) else 66560+384*B+(161792+1024*B)*B^(L+1)
def v12 (L B n : Nat) := if n=0 then 33792+192*B+(135168+768*B)*B^(L+1) else 33792+192*B+(135168+768*B)*B^(L+1)
def v28 (L B n : Nat) := if n=0 then 17408+96*B+(69632+384*B)*B^(L+1) else 17408+96*B+(69632+384*B)*B^(L+1)
def v60 (L B n : Nat) := if n=0 then 9216+48*B+(36864+192*B)*B^(L+1) else 9216+48*B+(36864+192*B)*B^(L+1)
def v124 (L B n : Nat) := if n=0 then 5120+24*B+(12288+64*B)*B^(L+1) else 5120+24*B+(12288+64*B)*B^(L+1)
def v252 (L B n : Nat) := if n=0 then 3072+12*B+(0+0*B)*B^(L+1) else 3072+12*B+(0+0*B)*B^(L+1)
def v508 (L B n : Nat) := if n=0 then 1024+2*B+(0+0*B)*B^(L+1) else 1024+2*B+(0+0*B)*B^(L+1)
def schedule (L B : Nat) : Array Op := #[
  ⟨4,0x0,v4 L B⟩,
  ⟨12,0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555000000,v12 L B⟩,
  ⟨28,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa6aaaaaaaaaaaa96aaaaaaaaaaaa55aaaaaaaaaaa95556aaaaaaaa000000000,v28 L B⟩,
  ⟨60,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa6aaaaaaaaaaaaaaaaaaaaaaaaaaa80000000000,v60 L B⟩,
  ⟨124,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000000,v124 L B⟩,
  ⟨252,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa8000000000000,v252 L B⟩,
  ⟨508,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa0000000000000,v508 L B⟩]
end Specials1
namespace Specials2
def v4 (L B n : Nat) := if n=0 then 66560+768*B+(68608+1024*B)*B^(L+1) else 79872+768*B+(106496+1024*B)*B^(L+1)
def v12 (L B n : Nat) := if n=0 then 33792+384*B+(71680+1024*B)*B^(L+1) else 39936+384*B+(106496+1024*B)*B^(L+1)
def v28 (L B n : Nat) := if n=0 then 17408+192*B+(69632+768*B)*B^(L+1) else 19968+192*B+(79872+768*B)*B^(L+1)
def v60 (L B n : Nat) := if n=0 then 9216+96*B+(36864+384*B)*B^(L+1) else 9984+96*B+(39936+384*B)*B^(L+1)
def v124 (L B n : Nat) := if n=0 then 5120+48*B+(20480+192*B)*B^(L+1) else 5120+48*B+(20480+192*B)*B^(L+1)
def v252 (L B n : Nat) := if n=0 then 3072+24*B+(4096+64*B)*B^(L+1) else 3072+24*B+(6656+64*B)*B^(L+1)
def v508 (L B n : Nat) := if n=0 then 1024+4*B+(0+0*B)*B^(L+1) else 1024+4*B+(0+0*B)*B^(L+1)
def schedule (L B : Nat) : Array Op := #[
  ⟨4,0x0,v4 L B⟩,
  ⟨12,0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555000000000,v12 L B⟩,
  ⟨28,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa56aaaaaaaaaa9555aaaaaaa9a555555555554000000000000000,v28 L B⟩,
  ⟨60,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa5aaaaaaaaaaaaaaaaaaaaaaaaaaa955555aaaaaaaaaaaaaaaaaaaaaa80000000000000000000,v60 L B⟩,
  ⟨124,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa5aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa80000000000000000000000,v124 L B⟩,
  ⟨252,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa800000000000000000000000,v252 L B⟩,
  ⟨508,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000000000000000000,v508 L B⟩]
end Specials2
namespace Specials3
def v4 (L B n : Nat) := if n=0 then 66560+768*B+(68608+1024*B)*B^(L+1) else 121344+768*B+(161792+1024*B)*B^(L+1)
def v12 (L B n : Nat) := if n=0 then 33792+384*B+(71680+1024*B)*B^(L+1) else 60672+384*B+(161792+1024*B)*B^(L+1)
def v28 (L B n : Nat) := if n=0 then 17408+192*B+(69632+768*B)*B^(L+1) else 30336+192*B+(121344+768*B)*B^(L+1)
def v60 (L B n : Nat) := if n=0 then 9216+96*B+(36864+384*B)*B^(L+1) else 15168+96*B+(60672+384*B)*B^(L+1)
def v124 (L B n : Nat) := if n=0 then 5120+48*B+(20480+192*B)*B^(L+1) else 7584+48*B+(30336+192*B)*B^(L+1)
def v252 (L B n : Nat) := if n=0 then 3072+24*B+(4096+64*B)*B^(L+1) else 3792+24*B+(10112+64*B)*B^(L+1)
def v508 (L B n : Nat) := if n=0 then 1024+4*B+(0+0*B)*B^(L+1) else 1024+4*B+(0+0*B)*B^(L+1)
def schedule (L B : Nat) : Array Op := #[
  ⟨4,0x0,v4 L B⟩,
  ⟨12,0x5555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555555000000000,v12 L B⟩,
  ⟨28,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa56aaaaaaaaaa9555aaaaaaa9a555555555554000000000000000,v28 L B⟩,
  ⟨60,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa5aaaaaaaaaaaaaaaaaaaaaaaaaaa955555aaaaaaaaaaaaaaaaaaaaaa80000000000000000000,v60 L B⟩,
  ⟨124,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa5aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa80000000000000000000000,v124 L B⟩,
  ⟨252,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa800000000000000000000000,v252 L B⟩,
  ⟨508,0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa000000000000000000000000,v508 L B⟩]
end Specials3

def isolate (slot h n : Nat) : Nat :=
  let plan := match slot with
    | 0 => Specials0.schedule
    | 1 => Specials1.schedule
    | 2 => Specials2.schedule
    | _ => Specials3.schedule
  let ops := plan n (2^(64*n+32))
  (compute ops ops.size n h).run' {}
elab "isolatedWord " slot:num h:num n:num : term => do
  return Lean.mkNatLit (isolate slot.getNat h.getNat n.getNat)
elab "isolatedWords " slot:num h:num n:num : term => do
  let xs := (List.range n.getNat).map fun j => Lean.mkNatLit (isolate slot.getNat h.getNat j)
  return ← Lean.Meta.mkListLit (Lean.mkConst `Nat) xs
end RadiusMini.Propose
