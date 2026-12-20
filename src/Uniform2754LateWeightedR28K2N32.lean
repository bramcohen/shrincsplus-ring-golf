import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,32,28⟩
def factors := Factors.ofNum 5351 10066 6042

private def p28 : Recipe := ⟨0,65537,0xd18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨512,65538,0xd7c5c1b3d2947fb00d7c727aedc6af2c00d7c812cb632f19000d7f9fedc3ff0a1d00d90295f4d7492de00d905c50cfd707ad00d7286c115acb1bd00d782939e0d839b700d7b38211aa34c0d00db2b911b3a6bd6300d720f70ceacd0e500db80946163c695400d771874f40bcece00dbe1d890f579a5900d7c8b2f96d690e600dd20ca02d521bb500d907ca47c6d043900dd3559e2c9a2b5600d7d1745c9483cbe00dba2cf749d28eb800cfd3b784eb2215300d7c75f3025b497700d7c8c52b2f8b0a800d7c9b047b64f30c00d7fbfc640007f3100d90394b8b754d6700d906c3d0dd7c23600d72aac71de369f300d784d3fe90ef1ed00d7b5c2722da044300d992469dfe0eb5d00d721e93e57bc37e00db027060868af2a00d772c802255c61400db442448e2f6d3c00d7ca5075c08926200db84e78b453656000d908c90ba6dbec400db9e57ca27a196300d7d3b4bd17ef4f400db03775c073267000cff515f41cc16b0⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨673,65538,0xd7b49794d61acae00d7b75947cdf57cb0000000000000000000d74d0d105e2ac1b00d7590e6a8911fd80000000000000000000d333311348e96ed00d3e33812ba6fcd900dd01d85a6b5db5d00d7d277b2032aa4800dd082824e7f36e200d7d8e872e6a54b600dbffded965f92a500d7b93b913e93b1700dbc0addb348f60e00d760c6de5f646eb00db2caa3abad35cd00d531a673e07535800d5069aaccc162a900cbc31c7c95b52b70000000000000000000d7b81a24e22630a00d7bade3bcef174d0000000000000000000d75022922fea21400d75c2e22b586c820000000000000000000d339eb0e0c6893e00d3eaa3962c8291800db5f00d1be3dd8600d7d5ca1cad50ca800db685c4d79ffb2000d7dc6f08786300f00db5df13f3bca28500d7bcc2262b9c35900db33bcc0c7b302500d763ed1185945c600d99c3cd646dadaf00d535928915dbee300d356a0edfd7478e00cb7f4285f3c4ed1⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨375,72109,0xd5e84b0919b4e01000000000000000000000000000000000000d51df39c17cd003000000000000000000000000000000000000cfb5adbbb9a1ea300dbb3e30813c74e200d7781e06996106f00db7fc11fbbb58ad00d744e109d84350500db35df3d4f5693600d5ec47a4d925aaf00d9b21b333f8edb800d52abb9ecd4aa4500d7ae1b2bd5a53b900d15b18e7a9a9b6400d10942fbde6696d00c7429b756b18691000000000000000000000000000000000000d5ee340f61ee4b8000000000000000000000000000000000000d5214a27e280ee7000000000000000000000000000000000000cfb35f87b9093f800db2b79336ef93d300d77c697c03a624800db089e30115c18000d748b299e6c3c2800d9acca0b3aafddb00d5f23838bd4732300d92ddc7a61ac44900d52e29ea2de079600d72bef11647994a00d15af842e75934700cf61db1e3910e2500c72e38466ea8e2d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨480,79464,0xd94b9a3f7571add00d5945f19e198e1000d90845fec66bce400d53871e5c88da8d00d779c68bc6d17c700d3982d676db60bb00d5c9226077b55ee00d1974bd2637f17500d36f4f7b3ac0d2800cd39138e0f66d7400cb2a81e2866cebc00c1ef00d5526b0e6⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨535,85248,0xd10531c7bf3895900d10c6a95c80d36f00d11128d3c4169e000cd70dcb9a9d699500cdaa74d7dd7920a00cdcb45d72aac7363ec5552f5d3312ff800c902542fb3c855800c9633e6df3a523100d79b1e858f40de900d34d0d13c0c2ff500d72e0275250762c00d1d9ed3ffa1debf00d58600ebf11066000d11464150da7f6000d39cf9a36f5bb7f00cde018cfe6eaef700d10feb2e020638300c99e8e813a8fb9200c76aea0cbf5ad2a00bf0f84dc040707300d105e05c00339cf00d10d192a09083e400d111d7680511a5500cd72440838fc12a00cdabdc266c9e99e00cdccad25b9d1eca3ec55f6ff6eac9a7800c903f93fb576e6600c964e37df553b4000d71dc020043d90600d34dc41fc49805900d5a630f2d0b8b6b00d1dafab93eb44a000d511ea6fa6cfa5000d11512a94ea2fd600d324b3cb5a7ae1f00cde1801e761068c00cf88d301ff26f7c00c9a033913c3e4a000c7018aa8871fe6b00bf122381a07db8a⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨624,89418,0xcd47c495b6e852800cd5090263dd34df0000000000000000000c9cb59aef94284b00cb07abc1d81b3f60000000000000000000c1f72515e5dcc3700c53aab5b24e587600d522424c78f2cbd00cfcd6d9930e5bc600d3962a470df5f4d00cf37f0170c8bc4000d1f17903e39dc2000cd56ad167ced18800cff9e42a98dd61b00cb1e4c7da35d13800cd5481e7998b8c000c5d8b6af35f244300c3a1dc3c096eba500bb32034e1cf9be60000000000000000000cd497faed4f5ae700cd524f48dd2ca790000000000000000000c9ce7122fbd3d4f00cb0945e2fdfb36d0000000000000000000c301dd7c162018200c53dbe0131eed7b00d394da24397fd3000cfcf85f55b5beb100d31cef2847d8fc800cf3968f84a9778100d15e7c1ede65ea500cd586ef93b03f9100cf671158731ad4900cb1fefc283c885600cbe8f5f8c2b21a200c5dc18b505715eb00c32c28c90598eae00bb337d9e616d9e0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨663,91739,0xc992a83825eb65f000000000000000000000000000000000000c724765f13be82a000000000000000000000000000000000000bf90eb90c2afd5400d1745db19f9d9e900cd24e80cd93edb300cffc097d00477ed00cb81dbaf845afd100cf2edea7b03f2f300c99b509b5a3442200cd2c07cef497b6f00c7488dce6472cc300c9856fe94de509400c1b548cbdf2055800bfd04916a1e0b9a00b719fee25969482000000000000000000000000000000000000c995dd5d21570cc000000000000000000000000000000000000c72737c9114b2b7000000000000000000000000000000000000bf9a2b94ac878a400d10428b1bc9872100cd26fcc0db2956000cf65101b8d693a900cb84b24b63e4b9100cdab71e6d827a7000c99e8e5602a800400cbaa66d058d5d9100c74b6db15556bc200c917b888437e74f00c1ba6b67dce932600bf4f48a0e9b6ec000b71c77949e89d9a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨722,93298,0xcd3cb0afbb82f2f00c96522d25787c5300cbaaa483ca50fb700c7ccc747ddd31e800c9f125a58cfee9500c5d9f9370709da400c7d9b8e96f7981100c35ac73335c8c5100c517c025e6e0dd600bd3a964b2911aec00bb3eb35fb52c2be00b199c0103541484⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨534,95189,0xc1d45f156089bb900c1e524baae02c4500c1f028ac44134c800bf01fb047bd16b400bf330461eaded7200bf4ef51e5bf3f3f3eb5938cfb5b41c5a00b90eaefecb6ce1d00b97010f4c62176000cb08dd71da4f11f00c59a5e70727f2a900c959ed3a1f3895000c5010084f2e399000c781a08a7fef34200c1f7a9e1b4f495d00c5551d10a6ed49a00bf60affd0a0876b00c15613883162d4100b9abaa4cb779fc600b7841c656d95cfe00af0bbd545bf779600c1dc8494039506200c1ed4a39510e0ef00c1f84e2ae71e97200bf08cca9e9eae7700bf39d60758f853500bf55c6c3ca0d7023eb5d5ba3949e243a00b9194bec9d2a77700b97aade297df0bb00cd47c88c75fafa700c5a00ad05ed4ecd00cbac19e47dc335c00c504ad1126da8ce00c9dd3b7d667336a00c1ffcf6057ffe0700c7a625082b9487b00bf6781a27821f2e00c3a7560bfb9e1e100b9b6473a893792100b9e04e6445adf6600af20b6f465cdc9b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨841,96837,0xbdf16a434097d5200bf01527ec55adfa0000000000000000000bb1ba5d5c71d53100bb510a92c3a2ac10000000000000000000b326928cd71f4bf00b551ee17c539fae00c720d93d871d37200c1bc506f545fe6c00c572f26811ab3e200c11175fb8aa8af800c39731debb49b0a00bf0754f2cd265cb00c169d7caeecbfca00bb74b853d2f597e00bd9280e9337a6ac00b5f2d4b6b923e6f00b3c2331b1945ffc00ab3bb871376b9b80000000000000000000bf0210883ec809300bf0ac6026f3b9fa0000000000000000000bb2b8b243b34c5400bb617bd43ca319a0000000000000000000b386a883357c29f00b5730b1269f086a00c96576d874c5d7b00c1c977f0785c69a00c7cb109d6a5dbbd00c11a0ed653d3c2700c5f7ec67742721f00bf10d8e41e6b98e00c3bfcc5dd3a5d1700bb858263d6a10e600bff21e289904ef500b70af8eddd1228a00b716926f7c9b78400ab84f0a805004f4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨959,97435,0xbb0f3efb5cdf027000000000000000000000000000000000000b7551478d4aa527000000000000000000000000000000000000afcf5dc0db6516500c332e5939f5caf600bdd6d78ee67350900c1885b247771f9700bd20cd9adebe63600bfaea03be7c2fa000bb169625923682f00bd82b46fcb9976f00b789d807216233f00b9bdd7b222e641100b1da8bfefb4401300aff72648227c29200a72d5f16a59d2bc000000000000000000000000000000000000bb2022b4c1f802a000000000000000000000000000000000000b77327f0ba0b415000000000000000000000000000000000000b134ec5246f5e5200c57bccbcc0a7e3c00bdedd3b69a0909700c3e58f4b1111bc800bd3003ddd336d1600c30a75d611607d600bb27a930675666000bfde90ec9a26dba00b7a91efdde3b26b00bd13e03f91e849c00b30fffd10ba0c5800b33756081296a3e00a790a4119f9f0c0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1166,97572,0xc191617c4be5a7e00bb0ad6877494a3100c10027ec12fdbb200b948d5d0778910a00bf1814fd38dcf8e00b73f3975d3d72d200bbefd51a16d695b00b3ba889ce8c2cce00b90f31f28b1426a00addd90d9964cb9000af27ab45a058ab300a3621377c002ac1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨677,118986,0xb5365448ae8a61f00b542ec0c682d47d00b54b3153270c5e600b11b29af4d8e99f00b1508fe1ad1004700b16efcf921797633ea7978ff5d2d1d0800ab09aa5bbfeeda500ab6a3af48aa01a600bf77b4aff328b1800b9b401e1b00c16300bd89072806d176300b7b3e23aa24f4dc00bb5c45a110da7e700b550d3cf9e721a600b7f08b4770e113a00b1824ba6c27716200b3aad97c8e5ffd500aba5542a8f35b8e00a9ae04747f9b1e5009fa92a2ee2b299c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨291,115973,0xb13cd540fe5896400b148d03a261db580000000000000000000ad373985f3a604800ad718c1ac8760700000000000000000000a51582aa4d592cb00a741335ab54b18400bb61fb71f6755de00b598d43741aae3200b97beb1e3c868e200b3a4148235b8a8200b75c214da28ad9100b1512fb99cc2e9200b505c0151c5607c00ad9883826cc511200affa89f741176fc00a7e03b96d19779d00a5d0369b5d91973009bd68a095bfb4c6⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨318,114104,0xad5519092d47e1d000000000000000000000000000000000000a9739c46270b78b000000000000000000000000000000000000a1a1a671d59ff6700b75f0d0ae0d5c1f00b1957a97048e0b000b57f93cc316c16800afa925c3545cd4100b36824804cee2f900ad5ed93c7a404d200b116acd94bdca2c00a9ad50eaff01a7f00ad16a84ff15f0bb00a3b8d4a056c7e3000a1f828bdd4ad02f0097af635ab34f5c4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨349,113229,0xb36b75ca834944f00ada203fc68ebd4f00b18fdb39afb4dce00abb9363422d538400af78e8f594b266400a96c0c9f388a69900ad1fe0821538e4000a5a4e2a8b5e578800a90db7357e4b682009f3796840f495d8009dd6815e1233225009339e783bf931ba⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨311,113941,0xa551920eb3409e100a55e73eb21b51ba00a566e9dbfb2465600a131aa9dcaf90d200a16d2ea9de8ebc300a18f17f4931fef53e9777a433973bd70009b0792c91b2434f009b6807134ce104600af7e483d72f036800a9b2dce1590a3ad00ada04b7bd895ef600a7c4d1c68526e7600ab8004a9a5d6f6400a56cad8011f082f00a9183f110df916600a1a49ccab75b54900a3d0aaf1dcabe5f009ba30ef6571a830009998aaa161bf3a4008f9a3ef5cd1c706⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨261,114924,0xa15b5f8d8649e2000a168180fa2d90f200000000000000000009d48b2c862c91a4009d88e7c2bb90fc800000000000000000009514f0e54b55a63009742dc3dc856b7f00ab8a607d6bfb49500a5bbab0cad8861c00a9aa49ea5bc541700a3caed0f15023e900a7883c6733fad4300a170f9edc72610100a523c062698f19b009db3d474faa54dc00a10e5cfb96deaf80097e15f93e50f5430095e459381266a1f008bd947c4ed48e49⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨287,115139,0x9d73109fd7665200000000000000000000000000000000000009984af2a528858d00000000000000000000000000000000000091a92e2db74fe1a00a796a74964f24aa00a1c6441aa9ac2e700a5b79180e100a75009fd6af770719b9d00a396b6337bfba98009d7d974ae3237f600a13339fad8448980099c380e4d371831009d27f39d19e547b0093bebc60cdd1fc300930b0bb6c8e1aa50087b8a0c02ad30d6⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115240,0xa3a83b3b3844b8d009dd67bd0a30e55e00a1ca0bea7d9de63009be6e75854112bd009fa68aef3fbc70b009988441bf73d200009d3a79cb55bd1e10095b770bed874e2600991e9a1459a4c96008f3fb260d22593a008de2938ac6597dc008338466b0e09373⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115990,0x956d77be9dc946d00957ac1b3275273b0095839ffe63a194900914c5064fa2cb540091883fa0f54ac890091aa2179e5c32890087ba17c648cff1d008b26b83a62bd429008b83015906ef809009fb7a6b5d39e0830099e643eae43ebba009dd615a032e72ab0097f0d202d8ff6e7009ba9ca6d6141e5b0095897f7413d2d6600993105e866ada8c0091bf6c914acae3c0093f610d2f114fb7008bbd8978aa2daf700899e8d3c0399819007fb28b5d0ff9324⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116412,0x9178f5edb8df7d4009186478379b40d900000000000000000008d69ca73f15f733008dabf9d432165900000000000000000000853d1d9a17bc1ad008772d3fbd9ba362009bbb5d868a8a1a70095e99bec9be9aba0099d94b63c4342f50093f431b01b41d2d0097af0bd3bac201800918f7430944585500953e1c347fdcecb008dd77cf578d4892009127cf0a1eab40d008909b9ea08636840085ffd5212b6774a007d04c0342dc098c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115887,0x8d8c920323100e400000000000000000000000000000000000089a0f597e38dd29000000000000000000000000000000000000819096549108ea30097bb495610ba63a0091e9b5ccf4dc62b0095dbb5732903f7d008ff7e0e36fa66bc0093b5f8bbeef48e5008d9781f0d22ef8b009149d35dc81f4c20089e2927fb0da6f4008d3e1b939de65c00083dbb439e90948800816bd98288a01ce0071d4508910f731b⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115489,0x93b8ef73989863d008de73a7990d623a0091da34b689fdd55008bf6342770c23c5008fb3dd7f8f3f655008993116d11f5285008d426502e96302f0085bd162210ac5cb00891e3ba4080bb53007ddf7ab3df1a84e00777e85aface51b20069777ef09214b1b⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116398,0x8550612446c685600856303fa22fcf9000856d913d548d19d008101427efb6b17b00814d1550cd2ee5300817269a045d187700752baff4257224300796b1c8395fd74c0079f0c566fd0be8d008fb2caf44200d770089decf666d0419e008dcd7c376a122fd0087e4c78cfda58b8008b9ae71faa3e68c008574c1d334b1deb00891b9784f37c76e008189fed7b60037000839920824b8d888007b1fe51a86b1eb3006d8576540cc24c200000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117984,0x8136fe1bcf10504008146d8825494b4b00000000000000000007bd786cd6889ebf007d3431ae7521b8300000000000000000006fc37971849ca890075766dda69bf09d008b9bcfaf86c50e80085c2db354841f160089aec5e6b7154200083c12fa3e53e92d008779347cbe0a0e00081515a24dd65d410085039db9bcb6939007d60d47c49633ab007f9ca9284d20b37007728f07101e21a20000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118984,0x7d24982d53f5a6300000000000000000000000000000000000077eafd0bc3d3cb40000000000000000000000000000000000006bd18bd951052cc00877b77a6658accc00819dec615834337008589c71c816b363007f99166758564240083566df186f0c80007d306ca264a3cb0007fd81315168d16f0079366a67067cdca007b881c35697cf3c0071bf9f14b6976480000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119689,0x835815afdf786e2007d765c8d32ae47f0081628d876001fc4007b6eea5b8281c9a007f3085b830fbcbb00790b69780565971007b978b4224875160073e70f7fbd2e0370077364d82254c5ed0069164662fafd2900000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 15036324271647368976147903666961447088535851344468908570898456

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
