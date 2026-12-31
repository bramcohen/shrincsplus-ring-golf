import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR32K0N21

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,21,32⟩
def factors := Factors.ofNum 5825 11643 6563

private def p32 : Recipe := ⟨0,65537,0xd1c91551f37b8d400d16daaa7f5fc70f00d3c91551f37b8d400d36daaa7f5fc70f00d5c91551f37b8d400d56daaa7f5fc70f00d7c91551f37b8d400d76daaa7f5fc70f00d9c91551f37b8d400d96daaa7f5fc70f00dbc91551f37b8d400d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last factors row) ck32

private def p31 : Recipe := ⟨1008,65538,0xd7fa893af6a68cd00d7fc274b59beb7b00d7fd373d5f791bd00d915732ba7e453e00d91be9cfc4a9bff00d91f989a7ee8a7500d7223de53a051d600d78a8539d07bf6100d7c31e258598ebb00db52e5a485f400500d746afa05d58b7d00dbb1570a565917300d79fe5c59a87ea300dd0da248589e24f00d7fdf083aa528d800dd3f351ecf55df100d921eedd8d1d6f100dd4c6278acc803d00d7e5c17c94aa49f00db986167a6cbe9100cf39f23a1c0ea4b00d7fca10fa92cf1100d7fe3f200c451bf00d7ff4f1211ff80100d916bf6b6958aea00d91d360f861e1aa00d920e4da405d02100d72525d219d05b700d78d6d26b04734200d7c60612656429a00db073d3d02c194400d747deec7c9233f00db50ec234f84b2300d7a17f64b47430300dba3cc0aee91ea400d900042c2e6c78e00dbf19aad4dd73b500d9233b1d4e91c9c00dd01bd33318dcd700d7e8a969747587f00db23f086a5a20f400cf6245b65170499⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨1112,65538,0xd7cd0eb86e7836300d7d023e1b06157a0000000000000000000d755f5d3fd36cf400d7633cdaad758ad0000000000000000000d306c2077322d0e00d3c227af59ad91c00dd178ada1ba16eb00d7f8a4aa0353e6c00dd1bfbafebfe0b800d7faeabe2dc6d1200dd0fe2594a39a8d00d7d23f43f35c45400dbd416e818c9aeb00d76bc8130dbc79800db2ecf4f7c3a00c00d526310a10876fb00d34f99f876ad71900c9e6a443647ac760000000000000000000d7d1947e33f72f100d7d4acc07cd1bdb0000000000000000000d75a1ca891e147500d7677100bd189a10000000000000000000d311a3aa23cf83f00d3cdee764c6bf8800dbb85c02d5141d300d7fcc9bf7d6852a00dbc0600cd9e174500d7ff5fbcfb5725b00dbae531e4eed82600d7d6ca3f088540d00db73b91fdbfb39200d77004aca61222900d9e0de150d5c74a00d52c5a8bd25e51b00d1f98c48cfe291f00c9c7aa6a0e9bc80⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨463,72718,0xd5e79fee260664e000000000000000000000000000000000000d512d81538ab179000000000000000000000000000000000000cf4d20dfa3555b800dbc22a81b4a397d00d783504e46c181900db884a6d0bcfc0100d74ac53f36f43ff00db38109dd23ce2700d5ebde74170fc7600d9aaddffa7db62300d5204f045c300de00d7919fbc826cde900d1290c56f9a41a100cf21d1ff0d4cbe800c54bf49f0e31318000000000000000000000000000000000000d5f010ab302e77f000000000000000000000000000000000000d518a0244c7c80f000000000000000000000000000000000000cf5a1a69313301300db65f2588676ff800d788d1b70de1cee00db392072ae1fb6000d74fd9603252e1900d9f3f7ac24e16d900d5f458ed6e787e900d957cfec172b0b300d52636e4466164300d744b9badf593bf00d13110ef433655c00cdc1a5feba5e2a000c54e478301da920⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨734,80311,0xd97a03ef5a0248800d58f511f7017c5c00d9295f090b45e1100d5307d33f63fe0f00d7a0acc71c1078800d384c14c3f49ebd00d5e7bc29bc7bfeb00d173038a7c29afe00d36bb4e7436e85b00cbd7258a76b915e00c96619dbb20962300bfe2afeb26d5b82⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨780,86316,0xcfd1011c4694ff800cfdec2c6e0426fa00cfe7cbb4e58ed8c00cd2e17c4d3f28d300cd628e7758b3c7c00cd807318249b9e800c38de2756b606b300c76c81a9644f83300c7fe5a6ff5dc0d800d783b35a9ae338b00d33897dd615e31100d718826caa2334200d1b51a242a2a20c00d561b577e05422900cfedf37d7cf94c100d3678c80cffbc2600cd936b2d7d8eb9200cfac787033e5adc00c92bce6d69ab31700c573a85724c0da300bd142f495e7efa800cfd28c0f2421be100cfe04db9bdcf2e300cfe956a7c31b97500cd2fa2a5a03228f00cd64195824f363800cd81fdf8f0db3a228c3a1f7dd74e367d00c76fae381e8f5d900c900c37f580df3f00d737f7f2f6ac19600d3396666947477b00d5c623441bc284200d1b64c526de180200d51fd7cb27b068f00cfef7e705a860ab00d327a791455593e00cd94f60e49ce54d00cf693f532a5855700c92d64b4c6cb1eb00c532eece4f7b8b500bd178b99496de0c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨831,90847,0xcd0f83a52210a7900cd1783caa8b23300000000000000000000c95b21c6951148700c996591b18e7c6f0000000000000000000c114da73b5899c900c3a2231a556fece00d50255ec7dc8c3d00cf981b635b7e92500d3629f75cd3b4de00cf0dd89d961342700d1a5ba04e858ebc00cd1d14ab649c4c600cf999342f41ca7800c9bdd8e39f442a800cbfa1173b21941f00c545b3e37f96dfe00c1a7ca2c8ec954400b92acde9d3b9c8f0000000000000000000cd116bc2b2a40a500cd19707944a30030000000000000000000c95e8c3fe17490400c999e33cbbaa24c0000000000000000000c1233d4c7bd95e100c3a9241eab1998200d3a1406b9a7b19100cf9a676b56554ff00d3203561b71598400cf0f777753cac0b00d15863e27507f2c00cd1f047676da57800cf5155d517562ab00c9c1771bfad4d9800cba7274a8f4026c00c54980fbfc78c6000c15deaf4f9d04d400b92f9dffefe8bc9⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨882,93437,0xc9374efaa6a76dc000000000000000000000000000000000000c5a07c424dca2f4000000000000000000000000000000000000bda790aeb17fb1500d136845a14c1af100cbe4e6ec39a58a600cf9e9a916890a8a00cb379ccb6677cc900cddef2e9136166b00c93ec3ace52ccba00cbc56c4510d4fd100c5dca8c5e7ad2f000c911016113eea6600c114bbe86d88d8400bdbe519770859fe00b3fa1916a114052000000000000000000000000000000000000c93acae6675d75b000000000000000000000000000000000000c5a6a0518eb73f3000000000000000000000000000000000000bdbe604f6f7581200cff688befa6dd5100cbe9593e135334d00cf51a4ff578fad700cb3aaa6e3d3a92d00cd87c6f25272c5800c9424919bb6831f00cb75cab47a21ada00c5e3100c6c9a61400c7c826755b7e3a200c11b0211c20f5e700bd727c5bcf6263900b50426a77f51bb4⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨957,95090,0xcd1de2298430ac000c91525ed94f39be00cb78e60266e618700c75cf29ecb2ba0c00c9a992e7f34b55100c558b3a981dadb500c783a021c070cdf00c1d5b8a73d66f3b00c3a6f63e093e3e600bb4b561fb6ae83400b9437e694b9feca00af2e4e600d63cc5⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨759,97006,0xc13ba73d736ef8000c147d9d5db78c0f00c14fdcaaabcf80c00bd3b4f95f6ad1d100bd7dbb7e1e4e47200bda394163837b9928b359f5a7e95132900b70d55104c4748c00b773e65a4db6b0200c983c194d900f1c00c52a0b1f28b017d00c7ef54f26a00ae700c36beae564dfdf100c70b0f5dee8269700c15551e2628b7dd00c3c0946f014d80600bdbb981f0870f0e00bf8ed8a84d0038e00b7b2ac083e0df7a00b52c4e07e5dcae000ab8304402f1f9dd00c13fc91ad6fdcc000c14bfbb33f0794f00c153fe880f5e54c00bd41effc718264d00bd845be499238ef00bdaa347cb30d01528b38fec12984f30a00b715ced30a5f9c800b77c601d0bcf03f00cbf88728c43a92b00c52cf75eed9462700cb423ff7a54e69600c36fb32216b1b9d00c95b7c06a00dff700c15973bfc61a51c00c723d591278cf7a00bdc23885834638b00c3037a9b9df841100b7bb25cafc264b700b786bda796bd9b000ab9307182bfb34d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨870,98799,0xbd36c8ae7a9d64200bd42bc94023ef730000000000000000000b93b10b7ef5bc9100b980a6ee1db2d410000000000000000000afdc243f06bd34100b33d814f828bc7100c58b39391479b4700c12d6d011490bfc00c3efa0cc6921ce500bf68f0730fd282100c30651a64d0228200bd4b158f7a81dec00bfb8a705d82d29c00b9af3e5bee0272b00bbb56c6f6998c7f00b3e4005051a922900b14ad175e26fbb300a7b2e28d232def20000000000000000000bd3f8fb6632e78800bd4b9c1274f318f0000000000000000000b948ed627f0787900b98f0b98fdbc85a0000000000000000028b147c0400c2776000b355b1efaa8b47800c9011f3e4e7e1d900c133e00308a692b00c74271507bf56a500bf7145257be8cc900c55550ccf9c306600bd5405b88d8a30100c31ead49215f81d00b9bdf953fd3eb2100bf1c93878b66d1400b3fdc9f56d8f94900b3ae7179fa9891200a7fee6fd9bbfa28⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1036,99613,0xb939afdc0895322000000000000000000000000000000000000b56054114841114000000000000000000000000000000000000ad65f232c213d9b00c186aeb9d95dc9c00bd28ea19b014d6200bfe694c791599ac00bb615cef9b04ab800bf00ab15682b80c00b94354d9e882f1000bbb2be763a5241600b5a251071aab64e00b7c4cef61abb0b000afa9574e5ef508200ad5bcc0f60a794900a37edaa7ef6683d000000000000000000000000000000000000b9483d7bca11e44000000000000000000000000000000000000b578482126b9449000000000000000000000000000000000000ade3fa367e74b8000c3fc55e8212b60200bd3378cc132548900c33c8e92c56397600bb6f0c6adb81d4b00c14df69ae2825a900b9520f983da771a00bf1ad540d2793b600b5bb5b43966f00b00bb2695d4c3ebe7500afd982a7bfba65600afc4890b222b0be00a3e15f522dcddf5⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1367,99918,0xbff158e6c35722c00b931994654c4ed200bf34b2b456e5e0e00b76c3f5b1aa5f2700bd43e492ebf882000b54dbdfc712d6a300bb0e0b92a2ce85c00b1a11507aff9bf600b70b40135f5b46300ab63f532f92053b00ab8a587260fe1b7009f6de06b5db0559⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨774,130321,0xb37401da0cefb0700b384fd9144208d400b3902505d3283c600af1a5cd6829cd0400af56007b6ea962e00af77fbc70d2c89d28a3ffe463fe4038400a79391e4a94637500a91822d5dd2ff8e00bf3eb4b23b2367400b94d2e795db30bc00bd2f0e5f672246500b72ce54f97dfb0600b9df2b00198f9a300b397be6ce26c24000b729e0ed2c2d4a900af8d8c09d82e00c00b1a47f4729cc06100a948166e274be5300a5f74fdbd4b6463009baa0984cf1885d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨238,125992,0xaf577f9839e469a00af669479aa56bf60000000000000000000ab17ec6ece9a7be00ab5658358427dc20000000000000000000a14ab451452b4c400a3cc9fae283e8c800bb0a5f7335ea95800b515a47cdcd072300b905e3b84a08a9f00b303c94259daec400b5aff1fed75029700af7123ae1e0735800b31e651f43968eb00ab8023f0830c71200adcfd010c585e0100a564c07c4d318c300a301d50ed3e0dd10097c66b9b5f540f8⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨282,123355,0xab5133c2512f563000000000000000000000000000000000000a735591238945c80000000000000000000000000000000000009ddd1a3995758f800b5d795017a5dcf300afed5be00fca64c00b3da6e88a48c7ce00add9bb1264a9f1d00b193909c998779c00ab5c9ae1d36016f00af15dabbb663bd900a770675499d2bab00a9dae0545553d8300a12d6f4f5ec5d8c009f07dc76c28971a00937f43fe68e2479⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨322,121941,0xb1b7390a4dc62e900abcabe50868c56f00afbec35da53e9ed00a9bd7f7ffada39e00ad7f9e8d00ef3f700a749b08a4eed47300ab06314ef64e6e000a34797ffbadac0c00a5a6324936a5345009b56ff607d56b620099c0e634a6e0250008dab6bfa50d3e25⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨248,122366,0xa3148a5d5bae10400a32034f792dbf1400a327de7b6c3689b009da7e57f8ce672e009f0245a3c6284d6009f1caaac801ca6b2893480516369d720009710d4ef4fa7ef900977b025481fc24e00ada27598e88c64f00a7b112dee4829db00aba665a98dcbc4300a59fe2a5523090e00a963835ba19ffeb00a32d16d9639ed4000a5cea9cc058dc2c009f2d6a7203766a300a13d388132026800097bbfd91fbfefb3009544b0d6ee1e1c5008b1718f4ad20d6c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨195,123204,0x9f036b4e8a0479a009f0e43c6cff93450000000000000000000999831915ff288f0099f7fb02a0728d300000000000000000288fc53c355731f4100933b06f7a55870100a987f865c8d53e800a392150320109bc00a789617f796192600a1802f03b98e11000a54ab4e8a40d1fa009f15d96276997a100a1b73f90f7edfde009b1c1454a596557009d542723fe4e8590093e6417f6c4d92300916e8c374fc0e9b0087353ffc55819d2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨234,123358,0x99f9d71d4c754e800000000000000000000000000000000000095bc1ed856c19be0000000000000000000000000000000000008d4d07b4a2e96e300a56eed5cb543b5b009f767429003020600a3706c68ba59d2e009d668423db8411600a13783ad7fae7c1009b0550cafbfeabd009da4c68d26561cd00970ad40ea0bd9c5009958be8f229ca4f008f9f780db175299008d7c78ece34106200830aaba15c82b06⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨264,123414,0xa15b30508ef6322009b6049d74dabe92009f5c650817e40b60099511783c73e4e9009d25f5dbcc525a70095e899c35d1deca009987dada6a850010091d43ef0ee26503009531da65dfe15060089e3ba2240f63fb008948d974919fca3007d348276f8f540c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨170,124428,0x919599f28cba2240091a6e41914b4f970091b23f1128e5ba8008d309516b31b0ef008d72cb95ad9bada008d9885befd755bc2881e4f97bf272f810085865f1d98e1a6c00870e0e6c9f8e69b009d498ee267cd27300974b2863c050e3d009b46de8b4f299540095382ce19fc5c7c00990d9b909bf57180091b9fb90c9de266009556f366c790e41008db076780c44630008fce3a4a7bc582700873be0b4c4c3e0d0083ec37ff017fbf60079a36eddde0a699⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨126,125279,0x8d7b7a53edf9cec008d8b7401ce7f2ad00000000000000000008926f9288eee33e00896b8f8d93d294600000000000000000287f551535b4786060081c84fd5ea16b9f00993185ee1c6e40e009330dc2feaa7ebe00972d7f42c2f1a9e00911e4c6e7d8dd5f0093f207a2128ac31008d96a0678b32ab80091452ac15541b3800899982b1370004b008bf1c3a0aa7f77400835d6cc7527c42700811a470bba7c0ab0075d559bc18a1ad2⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨171,125186,0x89725de3de6740c0000000000000000000000000000000000008542bf69c49f0990000000000000000000000000000000000007bf7e1677338f1400951b7f6e44fadb4008f1a200d329415c0093188eb361190ec008d0a388a6d20889008fd3b4a982ebfaf00897eb10409454c7008d37ed50a379741008582ff0a3e70e850087fb62657f14c24007f2f422b179505b007d26097606566000071988ac6eb717fc⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,124956,0x910ac627f144c28008b089d7f6ca9024008f087f368ec7aeb0087f4703b60fc933008bb95b3f01f9f2a008566ee812b8ffb3008923923b73c55980081567e6b1c23bb20083c6362ba6d688000796e6d87a38627f0077f141796eb38e9006be4ecb67615021⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,125520,0x812a3b658901e270081366441c7792d700813e819f99ba72f007bc42fddad2b379007d10ce3d326d4ec007d2b36844009e830071167394b63f6d8007518bbddbc114dc00758282579434380008bf25f74587023a0085ec98d621027090089e9897c37aea020083cbde30f85621c008790ae3dab83934008143e152125ca250083faa1ce350580c007d3bcf05b988bff007f5604ab6d9fa8a0075c598bdb3f17dc00717c11dc067cd2400615feefd38f6d98⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,126026,0x7d0f2e50a68cfb6007d1a8f0bcf01a550000000000000000000779e5a790ce466d007900403261e30e000000000000000000006b9d24dc6771b10007116a5ceeba76490087c02b1ba21c1a10081b9964dbd5d6fa0085b6da0f41d6fbb007f9b730b3075a29008367f7bc3f6207f007d226afa9a88f1b007fd1b4c884d6ab4007920961e32641a7007b5c3dce5b076090071c46ab3db0a35800674e61e53629d7000577478db1603af9⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,125878,0x77fd32445317d9d00000000000000000000000000000000000073a5d80067b769100000000000000000000000000000000000067963a664fd636f00839254e5a997b2b007d8c9e566db838c00818ae8847d9a8ce007b72da9ee941c87007f45cb0a88d97e10079073047fee657c007baa28dd35e5122007500a4ef6187a0d007747eb3ddcea765006d43f39422f208c005ba8d6061448e0200000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,125890,0x7f6a2a0907d850a00796501bf5202a0b007d62f59d1d0669c00774cecbdec980cf007b22b5e16a5821c0073d130e9d590c3300777167e2c88ace3006f978d311abd2450071ff01afccdc3c10063d81c6c35ac1820000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,127345,0x6f50ab1c98daf7c006f662d40ef92cd1006f725ad95ddb1c400697a4c352ef9b65006b0293f98c03940006b24c2627b70d7f005b23ae17973e13d005f64ae4e501b489005fe8495fe1d4533007b40c1e2f215fca00753a9918f615412007934dc207d1ad1300731e7a7b082cab70075e589a1beb3720006f7aa71d88f8d9900731940c6be047ba006b3a5a78dce2109006d113a707b5196a00611b0ba8bce49770000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,129630,0x6b0d6a75f20a752006b1e5de23c5cecd0000000000000000000650a0b07b0494fc006586ecfd90a1919000000000000000000055b7695bb2397cf005b6fcc55b673f6300770e67ac7f5a09300710721c9c93e5ab0073fe82203dce52e006dd46dde870202b007186c368f39f7f8006b2993568513278006dbb181d3dc96440065d3c3e6735bf080067cade03663fcbc005d23de2303a126a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,131605,0x65af3d80f3ab4370000000000000000000000000000000000005fbf4db563ec18900000000000000000000000000000000000051c51b8309b413e0071b5735aff19236006ba6d163b247160006f96354b827ca000069716c58fbf60a2006d303ac55acbd390065c64b29cd9a57a00695194e96f748470061482adde547190006372780d995ae7c0057b7b1bc972896b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,133493,0x6d555c98e4931ac006747d4e4f080a23006b37bfe67b90c30006518d080403c0100067c6c94e43d336700614af2ae4fb372e0063e29488dfaf3e4005b87cb255e6d50a005f04fe424906706004f0ed6fc5947cfa0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling20 : ℕ := 36617354771879792788545004928094826054645041335109294896082
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 41980645748692958221478930221353287334816904749501787527282
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

#print axioms bound20
end Fast.ShareR32K0N21
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
