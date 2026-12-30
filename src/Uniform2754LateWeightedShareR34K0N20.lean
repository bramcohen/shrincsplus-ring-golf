import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR34K0N20

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,20,34⟩
def factors := Factors.ofNum 5913 11901 6650

private def p34 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d575c4ff30eeb5500d575c4ff30eeb550000000000000000000d775c4ff30eeb5500d775c4ff30eeb550000000000000000000d975c4ff30eeb5500d975c4ff30eeb5500d1d3363efd2a62a00d175c4ff30eeb5500d3d3363efd2a62a00d375c4ff30eeb5500d5d3363efd2a62a00d575c4ff30eeb5500d7d3363efd2a62a00d775c4ff30eeb5500d9d3363efd2a62a00d975c4ff30eeb5500dbd3363efd2a62a00d9014856b0e6bd3⟩
private def g34 := p34.grid factors row 34 Table.last
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) (Suffix.last factors row) ck34

private def p33 : Recipe := ⟨1213,65538,0xd5b99966566eee5000000000000000000000000000000000000d71eea74fb5e95e000000000000000000000000000000000000d74944680878f1200d900d73b8427c8b00d3f362df373b0a000d956d4531eb567c00d54d6a22871fc8b00d9c8e625cc2b78f00d5ba09d61d0109100db2f31f640334eb00d7206d439a329ba00db88b8b8ca0b11100d75575ffb20652000db91aa54fa7daf900cf1220f308633e7000000000000000000000000000000000000d93f495a89db548000000000000000000000000000000000000d99eba2c112865a000000000000000000000000000000000000d9db66b12350b7400d797152c2feb93500d76945d1161bf3800d90fa9b175c9e6000d7e2475847f809700d969e5252ec07eb00d93f9b067ae42d200d9dfa1bc2ae0b0500d9a0ec1c0c959a000db346f0ce4c056600d9ed1d9cdf7a42b00db24ccf88b4ea1800d14c1dcac415d2f⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨1484,65538,0xd9b0dac3d55f66600d966c010fe5dd8a00d9d45a0c03c343500d980a7ee50d209a00d9e4aee08c3a87f00d981af1c324775b00d9cb90398a77bae00d9513f3f669bc8e00d94d992fe32de7d00d7359e81cd6b6b200d1983767ada0ba800cd08e15d9e6c1e5⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨493,70020,0xd7bda8f1006541d00d7c47bdd54bda8200d7c8f73199017a400d5e3fb934836cfe00d709d5f53b2066700d7176c07e792af526cddb8ea5c23beed00d1d49cc39850c9a00d34a26a7000bdff00dd7a3d6630770f700d94998dab6add7a00dd5701aeb014e1300d92588c8c33f3e800dd1dafdac2bab0f00d7cc04dc85e36a700db9bad71c5aa5cd00d7200b175c1d78c00d9a163fd341d2a300d384cf0dd22341d00d12279d75082f5800c76e279c0376ff900d7bf181bb27495600d7c5eb0806ccfb900d7ca665c4b10cdc00d5e61a1a2f1d02400d70ae538ae937f800d7187b4b5b05c8826cdf9e6380fe14f500d1d8fb561f6428400d34c55f043958f500dd32a15aba0e84f00d94a782928d3e8f00dd170a6628fc46700d9265c9064b233000dbd2767427ab7cf00d7cd740737f2bdf00db51e6acf617d1800d7211a5acf9091d00d95884372c2fcc300d386fe5715acf1300cfc39076b838a1c00c775d1c4ba4c5f6⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨858,78137,0xd57b44123869e0900d581b86fa7a37490000000000000000000d35fba254165b0700d38308a148ff29c0000000000000000000cb37a2abb9927a400cf048c4c235836600dbb84334b36eef900d770cf40e4e796700db636951b86116000d722873b3e4abd100db02a8d6158132d00d5862ccf3d00a1200d940e85bbf4445e00d39a4fd65c36b8b00d7111d3f4d9884d00cf9cdb3723e4d3a00cbf623e706b49d300c37796d3a5b782f0000000000000000000d57dfbc6b7577ca00d5847462f5f9dc30000000000000000000d3630897a0e0fdf00d3866cd2f90e7270000000000000000000cb4c930c9608c1500cf0970985233fbe00db679aa7517fe3300d772fa7b81a194000db239b16d0876f100d7245b029c5891400d9a9fcf44b6dcb300d588eba6fb15db800d909bfbe75fd41900d39dc1d4ddc2cd100d5c70aa51db5a1a00cfa228f18565f2100cb9c87b565c36cc00c37ddf0532b0cd8⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨911,83833,0xd310a3cb42d7b4b000000000000000000000000000000000000cfcd2951d6b033e000000000000000000000000000000000000c7d9aa01e089f6000d9819ef0ea2404d00d53a813cd2c834900d92100e0180f0eb00d3c9e86ff64e3d600d780ab304e9c5e900d314e8d35abd94100d5ac0d0af1a7a5600cff8673a545e77b00d33519258e8327200cb532b89513e30300c9057c22ab914f900bf309950bc9809a000000000000000000000000000000000000d313debc7b1d958000000000000000000000000000000000000cfd419e970c7907000000000000000000000000000000000000c7f9ad5ca44f67900d93c85a5e1e14e000d53d92c92a79f8100d7dce301e2b146000d3ceb2e7ba239b400d73ea13db1dab0700d3182a176995e8800d564eff40a3345b00cfff927ebbbff1300d303fdcadc6ada200cb5bc5ef818d4d900c7b437d781c619700bf3a32dcb81012b⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨995,88271,0xd5d05f72986ac1600d1c8f1a18fa5c6000d54abbaa3b27edf00d138db5cf0e844b00d399fbdc44c905200cf5909bfa8a9a2b00d19cda9eaa7dd0600cd0b93d83a49c5600cdeb6b19f80323800c576af11f9ed56200c376a5cc450d70c00b9522446465646d⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨886,92443,0xcb567a7f0561d8d00cb62b023454eadd00cb6ab4f84369eb300c764d888d9454e700c7b085245ab09ed00c7dba363b1f39fe00bd73c80caa7718800c12eab5b3b6258700c1a2a7c8a5a238000d36bce9cdf9f07e00cf1d54839b81c8d00d1e881a6667c4b800cd6f8413416fc6900d1172884a593a0e00cb702b8cebce10e00cdf01378705ecab00c7f6ffdd8d3c28500c9c3391ba95b1df00c1e9a3cbe53029600bf41e96db445d0700b5a6ac7efd7cddd00cb5901d8180b13d00cb65377c57f7e8f00cb6d3c51561326400c7692875cb8a8e500c7b4d5114cf5dec00c7dff350a438dfc26bd95ecf23e80c2400c1342a16209cfa600c1a826838adcd9f00d3942bc7b97ca6200cf1eea7c7f778d200d311422e853e2bf00cd71b0808ecdd7700d13a4b9c743875100cb72b2e5fe774be00cf1b1b2c7ca757f00c7fb4fca7f8168300cb0cefb478b1fe700c1ef2286ca6acb500bf779858945cf9800b5b0f80940f590b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨864,96065,0xc759c14ea740f9900c766552bb6025400000000000000000000c362c90af341e6800c3b1dfcde841d930000000000000000000bb01b09a5d1bd0900bd6290c5e01ee5300cf96fe72cb8ac8900cb3a224bdf7927100cf067555e22b6a300c983635e176d43e00cd1e63519ee983000c76f1b303e21c4100c9ecf9d9a50b74800c3e6d5a6d880a2e00c5ecd198444254b00bf0f3e2d359ea1600bb69241898f029400b1d76ca1c40fc7c0000000000000000000c75f2b83343fb9600c76bce588c9e8d70000000000000000000c36b35f3b495e8e00c3baa5373c8a2530000000000000000000bb220bb4c113e4100bd70247cff5032900cfc562e45b6475b00cb3df1ffc42132300cf268b25b9e039b00c9886f9ed07059c00cd434f2877ef47f00c7749e8ffe2cd2f00cb1979f98f32acb00c3efd33939722d300c720f4bb0ba4a5000bf168c9ff7b11e700bba16e10736b31100b1ebc3cef890056⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨812,98181,0xc35f51357f833d5000000000000000000000000000000000000bf8b1b20cca169f000000000000000000000000000000000000b78383c43403d0c00cba62e9e05a71c900c742dc304c815e100cb0a9be943ac7af00c585c3eb5f480af00c91d3ab59399ac400c369c2cb39f972500c5e78b5210e05a200bfd5efd48561d7900c1fbbd367d38b0b00b9d8b8972529ef100b782ec9b033e42200ad9b82484308c6d000000000000000000000000000000000000c36d4b1c48850cf000000000000000000000000000000000000bfa1c70e71db941000000000000000000000000000000000000b7d93d77b243f4a00cf9c35bc221cedf00c74cf4ac346df7800cf044fc27d2743f00c592d68ac853be800cd167df691a127000c377d87b4455c9700c9dc07339ca24d900bfed4907127069700c5efbefa57bb7db00bb012b45b57d7a500bb79c8ec49e6a5b00ade4512fc70ea14⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨2057,99270,0xcb9c3c02397eb3800c352d695169a80800cb0167be5ed6efb00c196092e6b8713200c90f7c44ca9981f00bf75a1e1d66aef700c5c57473d7815c300bbd14a75d4039df00c1be9aa59d281c800b56f4dcc6bea37e00b73cfe17e1a65f500a97d158dd4879cb⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨1187,130884,0xbdabf847d62ab7e00bdbfdb99d5f429400bdcceb6f39d41a100b93c338f000f70a00b980c26fcacf98600b9a7d2b0057a37426af1bb070eb5bbd400b1abfdc2ed5938800b32810ca529f03400c973cdf5b4412de00c3862dd13a2ff2e00c75fdf23d3e16bc00c15e66597eb1dc000c5140f029f2807200bdd5d190dda69c600c152b9b09bdc89e00b9c09c7cfb3f43300bbcd3e21242fe3c00b35a4b07a4da83c00b11097215eaffd300a5b36f360486db2⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨228,126749,0xb9850d248887a6000b99688ff6e1d8cc0000000000000000000b5328a6ed1676b100b5799fcac9960560000000000000000000ab618d6aca6e2a600ade689c17d18f3900c536f8a8823265e00bf42068e11e3ee800c32f98f0638180300bd2ae176b23a81900bfef7af5e229c4b00b9a2c7a2513882800bd4314303cd7cac00b5a93e660787b8d00b7f9f25033d69b700af7834eeca0c42200ad093b5c5101f8600a1c7c7de6242765⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨277,124277,0xb5777e739d4cfbb000000000000000000000000000000000000b14ded9e9ad6871000000000000000000000000000000000000a7f631deb0d47da00c10f794b3ee443500bb1a0f75f31b40900bf0eca92e567a7400b90c375f095ae6a00bbc71b2b5c44b8700b58491986d8fe4600b933f9b02b26b9200b1908ea3d2c956900b50025b22096b9400ab3cf58f0f9a19000a90b8f218f20add009d7ecc70f48f0ab⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨320,122932,0xbbf158c820356e700b701e7a09175d9700b9f554e5613b86a00b3efdf53cfd42e700b7a940ffd98e4ab00b16957103d5d2fc00b51e141808b5a8e00ad5e91b6dbd66ed00afc373e33dad34d00a5660941309ce7500a3c3b89edc4fb020097a7649e11ec1aa⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨241,123333,0xad2a6a126714f4800ad373364013c80900ad3f993678bb0bb00a7c1aeb5f4b24a200a91269f504d244500a92ea8e38a7117c269d4b6d32d799d7d00a11a6aa28ef924b00a1893fc98673f4200b7d1edaea6b54a200b1dee32a60af38200b5d24525b415a8200afc78140c0a4eb600b3840e7f60765c900ad4551df48a9cb500aff21e3f6ca685400a9409560fa07f7b00ab4fe8507757c0400a1cd14647af2bb0009f435160990721300951300f3dfe8a0a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨193,124063,0xa915013b80d605e00a920c892fb2c57e0000000000000000000a3acd6816b8446a00a5098366228d123000000000000000002699c4f5e3d0ec0f3009d437d551c64d0b00b3add2a6a52f3cc00adb620164a0024500b1ac2a2b6ac135400ab9f3d0e9e44e9800af649ff424a832200a92905b9c8d37c000abd49087ca8734e00a52bc0aee88e52f00a7656b6e77d03f0009df5c709f18c855009b6a07e5e2a219d00912dcfa8e0e2056⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨241,124099,0xa50b9960c85e8ae0000000000000000000000000000000000009fce915805f1578000000000000000000000000000000000000974a0ae1e14f23f00af8d47f1666b0cd00a9930c50b29763400ad8c57ef5bda2e000a77f372027c288100ab4c73b3304a9af00a514a46e6874a3d00a7bcbe6a33e74d000a116e00ae69418900a3673ec4120316f0099a7966bfaa67c0009772fabcf6fb5e1008bfe833dcf21b0c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨285,124092,0xab73dbd57d6a99f00a5771c28d4f6b2300a972edaf44d737a00a3649b118f78ad900a7369b375288eeb00a10006b2a4dd52900a39a07ac287ea31009be35dedafee959009f3b1a2fc5090640093db38a57eb084b009339525f728384a008718800602bad57⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨204,125122,0x9ba38f491988a24009bb5ade185aeb38009bc19460b2ead11009734a6f7b79125d00977900d866db29500979ff2e5b562487268bc22602d780f69008f793f82e48d3950091062d9805e76b500a75d74137dd59e800a15cdfef8f964b600a55872c668112e4009f46a00b388419b00a319c366c1823a1009bc9afef8282ec3009f623cea517274d0097b8a988e7051be0099d1ee466aced5e009133319c8cf1f94008dbe78cde471ebd00836f2485e47b2de⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨156,126058,0x97835fe52ca4368009793fd40c0f09150000000000000000000932541f99c58ab500936b990ad3a67e000000000000000000268935e4d8e633ecb008bb23feec0977f500a340d8b8be9d759009d3dbb9f19ae24600a13a6a6bad2038a009b2817c27306f9b009f0143da4f5029f00979f9cb8a906955009b4b8300000d46d00939abcf42e613b80095ee9f254ef2003008d4fabe87dad9ba0089f51a88d4ac29d007f9630be5a8efcd⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨200,126080,0x9374c98c152bffa0000000000000000000000000000000000008f3bf4a3ca8dda400000000000000000000000000000000000085c5362c5b4f247009f268f2f06afb920099229a84b21a054009d212ef1095133300970fcece19827730099dcf55ca7a195e0093817d8ae8b0d59009739670c8fa4fae008f7d600c3c003830091f0f9b81491ec700891d790607aaa2c00870279bbdf5f0bd007b5cafc8be70e58⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨231,125973,0x9b11e9955caeebe00950d101b3033de200990d2233776d61b0091f7ce960ba85f10095bbc137a7631b6008f63f163255d7180093205e8d8915471008b4ad04e4406eef008db54c6ad5853fa008347f5cd8eb51c80081bb9d57bff4e0100758dcce8f343689⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨128,126857,0x8b23f81cad6d5fd008b309089e8bdc97008b38d63ffb56d600085aa88281ddddf30087040b87f48499b00871eb2fb0c5cc71267b4297fc01eb5cb007f0761260cd502d007f6ce6e18cdf22700970004a4cf31d89008ff2be1ba549a670093f1e30ffe9496f008dcc9c0a770d2b3009191d237c46f312008b3e79084b68c9f008df31291cf2680a00872f9ce5a755576008946d6183c77276007fab08d0481efb9007d47d6db8fac2f800730deaa9d03d464⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨91,127572,0x870e9b3a028f18b00871a29c2e6cc3250000000000000000000819931f6fb4d01d0081f9cd01977ed7e000000000000000002677c399e10a80599007b3260a3005e5640091d408dde714b68008bc561f282b0c94008fc5609434499dd0089a1b6b916edc3a008d6ef87383651d70087223f64526e9520089d4cb31c24704e00831d441a3ca854c00855d3f340accf24007bd6927d8465e4f007975e49dd1f4a6e006f2cecb9e207d74⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨141,127349,0x8305d65610786f40000000000000000000000000000000000007dbc5ec23e51c61000000000000000000000000000000000000754cf0f93e05528008dacdffbc346d4600879edd3ee01d5c5008ba10cf89959429008580795731071880089550e0fff1341900830eb10443603000085bd8c1ad4f8187007f0b45c6ca5190500816161b680dca3000779596779b927f5007582f9fb842b5e7006b0417bdd1df0ce⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,127019,0x898ef1ab9f112c80083810da52fbbb6e008784f55235998de008165de3366ff00c00853ea36571ec436007df73a4f102bd1f00819c9f13da08f5b0079d49814b5f66c7007d39c89bcc714710071e237d4dc744340071450011b9abbbd00652f88ae07e2883⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,127544,0x799e8b3973d56550079af9780c6823a00079baf800cf57d69007532f0559a20da0007572d97add8a251007596fac60cc50fa006969a9d9f5f5065006d7040228e1ac85006dfb7356a0a0ecf00857149a31dcdec9007f6339c71b5b9e2008364d6f3b2d6470007d460fd0b61f0e200811ee3218498ac20079c280c08158541007d63992dec28f790075adaf814907be70077d41f002decda5006f29de66b41871c0069e6d86558270000059a6544a5363f19⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,128021,0x757687a4657814a00758666d48a452e9000000000000000000071175149919ce3400715a46e2c113d0e0000000000000000000650b6ada9cb9c2a00696d40391160ced008149914cf20bf57007b3c0f711cc6448007f3d92df4d31a58007921aa235a8a733007d000079f681b370075915e02edb52a7007944eeea6dc834d007186672a79b1f150073da70866d09180006b28db6cee8ad63005f9d0fd18112cf9004fb0c175b12ffcb⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,127837,0x715da4822e5616a0000000000000000000000000000000000006d1b0d856690d8f0000000000000000000000000000000000006106e3604f965c2007d25d35c93d1894007719f43cf81b85a007b1be4427f1c4c30075036819f7300db0077cc895e20f59070071699202066b9d4007527b31549a2bcb006d59471566b42bd006fbd41a31d7f8680065a89eb758822110053fa830b73d0f8600000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,127818,0x7906d68bf68eb6b0071f8786997e75d40075fb4dc6d0f586e006fcf0bec988426a007398ada4ddf6ee4006d3ddb8e913fcf8006ffe3122d0a4300006910c120b3cc6c6006b5a158cee1d71f005d31862033e415b0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,129258,0x67c9e6fb4aafab30067e74b7fed8ef690067f7efe802164a70061f95a5639791c70063599b8ac2a5b840063875bfd30b57a500537984a3ab4daf80057cda5e04ab49c300593bfdeb3d71d2e0073cf04faa63714d006dba288cf0a5c910071b725ad7586bd5006b8c7647102a0c7006f53b24e1d1a11a006901a36e317e8b6006b82f3f445611840063a4435949f4509006571291fb0e884c00596e57b38c741e50000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,131525,0x636d6d55c3c49e500638488e63053d7f00000000000000000005d6251146c2d41b005f04b1c79f1a2db00000000000000000004f1c5cd6f3ad0600053dc097562bb41e006f849889548e6c80069703ce7d748647006d697b9b04e4550006742ec6537c10e4006b107fb4a99dcee006393d049a97f9390067302194e638783005f3817cda85ffb300613544258acbdd9005579c2d2abc8c7b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,133482,0x5f23d055bc93be60000000000000000000000000000000000005928eddb87206e80000000000000000000000000000000000004b2539d3a8e6af5006b39412c36748fb006526e3b9f74441800691ec16019ec97b0061fbe40229bcc960065a734787652bbd005f337e8d13e80aa0061ce5a99c7d2c650059b4ab3e6d08a5f005bf224524292e0800511c8badd1a7ffa0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,135372,0x65e789e870a2b53005fc80e31d54f9a90063b70134ff78399005d81181372e5e1800613b88fa16cd1cd0059bedf19abe1c12005d499d7cb151d44005503853a1cccf1f00575e3a1ae25df4100475e8b78fd3af090000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling10 : ℕ := 476737714865051316981737437439144061480208963973450563584
theorem bound10 : Shared factors (atLoad row 10) ceiling10 :=
  h0.shared (n := 10) (by decide) ceiling10 (by decide +kernel)

def ceiling11 : ℕ := 612532603335009688399287957464382587774539377076983595008
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 771569407605010826006201029039629032349191469644704239331
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 955782205685771672950866940956312044018977851529638974875
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 1167151874704226137735204065419137853669197929964516778152
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 1407710930402629598945510200614719425180397478057775820624
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 1679549229042804266103566702401906822326752562020676776024
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 1984820510307217410173642107215263769641902785022992281367
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 2325749763587698833357030477257160138086200512759337275875
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 2704641404180048279409802376967501468321135484562107011209
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 3123888250302437738652803202282147400834981221046519495602
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

#print axioms bound10
end Fast.ShareR34K0N20
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
