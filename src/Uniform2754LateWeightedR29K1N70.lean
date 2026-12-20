import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N70

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,70,29⟩
def factors := Factors.ofNum 4257 5089 4409

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d33fa7f03529ad8000000000000000000000000000000000000d53fa7f03529ad8000000000000000000000000000000000000d73fa7f03529ad800cf8f91ec427418d00cf3fa7f03529ad800d18f91ec427418d00d13fa7f03529ad800d38f91ec427418d00d33fa7f03529ad800d58f91ec427418d00d53fa7f03529ad800d78f91ec427418d00d73fa7f03529ad800d98f91ec427418d00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨43,65538,0xd572eea512d797000d544f4112b3e54c00d5ef14fcc29560200d5b1d490db6de4800d749f9017590a2100d71fb8a5f36864500d7b673f56a953a600d7788f445a9543300d91cc4da5be5c4b00d7c4618d918a01400d91f6162361969500d32e78ca0fe1983⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨36,65538,0xd77bd8646f7dde600d77e63ff36dfd3900d7800ff3c340d5b00d74321bfbe4c03f00d750719ce3f8cfa00d758075dffe846600d32eb6fdd32a33e00d5185d602911e8100d55e62358fb67dc00db7d7db7383937c00d75eafb7bc92bb400db9ea7930bc8d9c00d77ab6cbd3c536500dbb1249209e247100d7813383e7c524900dba33f633d2d18600d75cd788ec688cc00db481abc245568900d5893c5b47f97bd00d7454266a10969800cf0d451370ec95d00d776d6d5f5754ee00d7796270bcd744100d77b0e65493846300d73e4b41f29df2e00d74b9b1f184abea00d75330e0343a35500d31f6f0509289e900d510b963c4111d600d556be392ab5b3000d905a999187afda00d75a545dec610ff00d91cca7a1be8b5900d775f202099467800d929f3abb36a84100d77c31f56dbc95100d9211958a743f9600d758010b20ba7bb00d7c3fa9d61f33ca00d581985ee2f8b1300d3a84526f6a77c000cdf7041eb107825⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨43,68973,0xd70be94222c3f3b00d70e5992913c6270000000000000000000d55abb600f4fb4f00d56c1ff27008f770000000000000000000d1337720250416f00d1db52aafd8c86900db9d807d5cc790500d76a59056a43b7c00db7f58206b35c6e00d74aee3e0a2e04a00db4b6c81d4cb02c00d71005a44ad75f900d9ff53614f4d5c200d57767d60accaa300d92cfc9132a361600d32f9661cf6237600d38581655305bfd00cb9451a99fd6a9c0000000000000000000d7030d8ebe8f3c900d70576767a6fce00000000000000000000d54a462c403ddad00d55b7919738d0140000000000000000000cffa98c77e2466000d1a2cd7481108ac00d91e609052b16d800d760c10a610e48f00d90a44f2552998c00d741923e5fcbf3200d7cdb25a069556d00d7071d7bfef325000d7658f93b2b8c9700d566a17c44861c300d5a583bea77efca00d3129b6a4b50e3f00d109c37b314fb1a00c9f6acca11110c2⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨41,76319,0xd5189d26add0195000000000000000000000000000000000000d3400eec8d58014000000000000000000000000000000000000cf3ceed9febdb9800db1bc51a9821aa200d5e0796c751100b00d9dab05218eb48800d589d059e75dd2500d96c7dafe59c20600d51b356dd271fc800d7ec2929d6f924000d34f1f2040a422a00d5eec6cff7779c900cfb89b9f472ee3700d1263bfee9188fc00c909d6708bb13f8000000000000000000000000000000000000d50420fa23d4d0d000000000000000000000000000000000000d31d526b9f932f9000000000000000000000000000000000000cdca99c13543c3300d78bad0afd906c700d5c845b6356341000d74c32f45ad8b9400d57314ebfb6157600d5ffb38abfc03d300d506a5eb76811f900d55b0157442856300d32be5a197df2e700d35da590e279d4700cf5a8ac4023be2600cd94d396344875e00c730a885737872a⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨161,81715,0xd599181c081b81600d3b929d273e865100d5421289f1d2c6900d34c344c8222cef00d3cc10fb336d56e00d1a882a33d29b1800d31e3840c4ad7f400cfa7cd92ee251d300d10257783cb248000cb839fb2fae763e00cb06feb93cd7bef00c351c7ab721c312⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨378,85827,0xcf208f5511348bd00cf28121da550a5f00cf2d00f1eca0f4b00cbbad01f616f7cb00cbf6bdc9c53c0d300cd0c71a144d846e00c53db47af0e463e00c77beeda2c746eb00c7f3ecba35c643500d5c093861b87b8900d16a4b75fd2a14600d5486dde6683dec00d1016ca961e2ee500d3aa94649a386cb00cf305d4d569021600d1d0aa5975e527b00cd174724682ed7d00cf538e65e4f30fb00c91eae294bb2e8700c7c587ec2fa171300bf70d2b9a681eae00cf2143ee4a47b2800cf28c6b6de63ccb00cf2db58b25b41b700cbbc4a1c59307b100cbf837c6bcfd0b800cd0d2e9fc0b8c6100c541a3323faf34600c77de635d3d9d6f00c7f5e415dd2bab800d51c9f4c77958f300d16b0f78e7c553a00d3a2f927c1a9fd000d101f9a8f1d223200d31139a693623bb00cf3111e68fa348100d12be0cc3ae422000cd180422e40f56f00cdbbd71dd50c88d00c91fa9d71f659c800c717a7cd693f7f600bf7544af22495b3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨436,88620,0xcb8f7330225eb0e00cb98fcfa3d3aaa70000000000000000000c9394c9ec69d15600c95f09b5b941edc0000000000000000000c3170d6027b40f700c50bdf77e3dab5200d34b6b08498444000cf084b3d05b557200d1d6434c3b400eb00cd6ba51b6f3814200d12802ac6fa8e1200cb9f9cc0fd7343b00cf3cf0367ccecea00c978156a81a9d5c00cbdc3f9a1295eac00c573600f18a912200c514dcec4ea8f7900bbddc8dc98fc6e40000000000000000000cb911ef78eb569700cb9aaceecd5f6e00000000000000000000c93a8d6a176d35200c96059a7e2e272e0000000000000000000c3176804dd4f48400c50c5a4fb9fcd8900d1a584af7fa252900cf096913a98124000d12ca65c73d08ca00cd6d29412cba3e200cf7bd74708a9cd900cba14f8df37014900cd992188a9adaac00c9796efa0bd8bb200cb35b136fc7dd0100c5740a588864f4b00c35b4cdcf4be27400bbae69491ad1d8e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨480,89955,0xc912408d2ab1dd5000000000000000000000000000000000000c5c00006214a0d9000000000000000000000000000000000000bfef36ff4cbe6df00cfcdc52f75483c100cb6e0b0bf7b70df00cf42fd87ab34abf00c9f08864b9bdd1200cd90d77e5d92b3000c9174b15656194900cba6f53acd5111b00c5eb087689683b700c9353fe9fcc139d00c1a2b854882b92600c160e7c7aabeffa00b90bda19d783cbc000000000000000000000000000000000000c9138e56f958697000000000000000000000000000000000000c5c12b285931133000000000000000000000000000000000000bfe6e9da1bef69d00cf25f678ada840f00cb702e26c0ddd6600cd9d68d83e27f8c00c9f33fe4d2ae39100cd01649f8cf64fa00c9189d1239e72e800cb112807d57d41300c5ec4ecb73cba4300c7924bd3ad4731f00c19ef1c44745b7900bfbbd5ee6aac37700b7dc1a764989ddf⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨504,90921,0xcf5d6eebf13135500c7f8c32ee52254300cde3051a5a95ebe00c7517869da300c800cd26413a7968a5800c57253619c5ef7d00cb2c5c6990163a100c33230da0e8e35700c797c6eaedbbcbd00bda8acc088a8eb600bfc017549b0ec6c00b5099cdc30f14e6⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨772,92219,0xc1ad98c5ed7169c00c1bab37db85005700c1c34ec61d3635100bf2011139acaf1100bf4b5d2e86b253000bf6408c0eef608000b7ab31accb2d34c00b9b8be9c28a60dc00bb1e1a5341a91b200c9a17e9add6c33a00c547a1b9c60fa8500c91b91a682447f500c3ad90eed63b11f00c7505bddf884eb600c1c92bdb0e9751700c549a5f9ff14b3000bf73b0639cb537600c1a1f0a3e981d2200bb46549a0530ba500b9dfdd05e4186a300b1ba5522987d10e00c1ad98c5ed7169c00c1bab37db85005700c1c34ec61d3635100bf2011139acaf1100bf4b5d2e86b253000bf6408c0eef608000b7ab31accb2d34c00b9b8be9c28a60dc00bb1e1a5341a91b200c9a17e9add6c33a00c547a1b9c60fa8500c91b91a682447f500c3ad90eed63b11f00c7505bddf884eb600c1c92bdb0e9751700c549a5f9ff14b3000bf73b0639cb537600c1a1f0a3e981d2200bb46549a0530ba500b9dfdd05e4186a300b1ba5522987d10e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨416,93075,0xbf0e1360c6c79fd00bf158adfc2f171d0000000000000000000bb80b78b65c03a900bbb4b1a75faeaaf0000000000000000000b55f2efd30977cd00b73b3872753c81200c705a85b97e5c9800c1991552a46778400c56085cb86a1de200c10a2e4a81b255e00c3a0aef6208734100bf1abd413e5764d00c19f2da3067acec00bbd7437348fc97200bf1e479c4fc61ba00b7aeecc5a84a42800b74b51de7754eed00af1124762341b160000000000000000000bf0e1360c6c79fd00bf158adfc2f171d0000000000000000000bb80b78b65c03a900bbb4b1a75faeaaf0000000000000000000b55f2efd30977cd00b73b3872753c81200c705a85b97e5c9800c1991552a46778400c56085cb86a1de200c10a2e4a81b255e00c3a0aef6208734100bf1abd413e5764d00c19f2da3067acec00bbd7437348fc97200bf1e479c4fc61ba00b7aeecc5a84a42800b74b51de7754eed00af1124762341b16⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨483,93048,0xbb5d2b94eba169a000000000000000000000000000000000000b90d4cae039f266000000000000000000000000000000000000b32ef976a3c5a4800c345c452f6488e400bdfd5d04002f35800c1b7cd000f1b0b500bd4c95983ee4cbc00c1059d2b828f27c00bb64643142f9c8000bf07d87c3140ce600b929be6c8260c3700bb70adce4b90c6d00b3ed9d6b4337d1700b39be769a3f022f00ab3ab25a7c400f5000000000000000000000000000000000000bb5d2b94eba169a000000000000000000000000000000000000b90d4cae039f266000000000000000000000000000000000000b32ef976a3c5a4800c345c452f6488e400bdfd5d04002f35800c1b7cd000f1b0b500bd4c95983ee4cbc00c1059d2b828f27c00bb64643142f9c8000bf07d87c3140ce600b929be6c8260c3700bb70adce4b90c6d00b3ed9d6b4337d1700b39be769a3f022f00ab3ab25a7c400f5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨573,92904,0xbf980f39d7d43b100bb3f38ce5049aab00bf13b23479f369c00b9a10db55bdb9b900bd475476a5a778000b7bc8c76c8ba2b300bb45bdfd283232000b565ba02ffd1bc700b7b22799817f68b00aff9075115fc26500afda579ba89117a00a741cdb5bdbc5c6⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨346,98421,0xb522b5ce5a8c26800b52b8a3e78ddd5000b53156d5c4a389b00b16ff6d7d75bfed00b1a69a91a62d97e00b1c5bc959342ef18aa9fdcf1e706747500ad0713737f73ea600ad5850ea2a0b8fd00bd6f6f364e35e7e00b7f94697c6e35b000bbd36745446c7c400b7362661c55393600bb0397d6051275500b5354a46e557c1e00b7dd7b036dacb8200b1d97e11f9dbbb200b51eb6445c94bef00ad8a0922aece62800ad36a9c78ee3bcd00a3e105fa967d3a6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨322,99616,0xb17237e899f978500b17c4f3d379213f0000000000000000000adf0ee72f9b30c200af1970a3d2867a80000000000000000000a7aaeedfe6ebd1c00a97bd0b1270c74d00b9d732fb4ffd7ae00b53fb2569bcd7f800b928b23b802f05a00b38507ef88d0bea00b748439863c63bf00b1835519ee90cc600b532bce2d8d9ddd00af2f5d931733f6800b18dd34bf12319400ab0488caa30032a00a9b101defa342b700a13e1dfff08c010⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨381,99877,0xade5b8d8e068ec3000000000000000000000000000000000000ab5f46a1c596274000000000000000000000000000000000000a576afdf1f391c600b72e182f77efc2e00b1964f92479e91100b57c21129543b2f00afeec4b1eca705f00b3a61c420fc103a00adef903d607a1ed00b18dca0ec25e58900ab83970b13461d100af0428d935c2fcb00a72d4ead1ee784400a718a4c5dc1990d009d75390026eebd5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨456,100160,0xb388b5e90caa5a300af05609bf38d2b700b1ec6ccc556c4f200ad3d087e62e71ee00b10fad945937e3c00ab3a93b2dce3fea00adf729937e72a8200a7d8883b453e8e200ab3935d16e0cf8e00a33cb04e8cd566600a34d69df1f5518600998c4a42c1bad33⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨323,101240,0xa76edb307b7f57100a779fce3843e0a500a7814c7d611a79b00a3c7a8768df5f8100a5053d0fb7b633300a5184658df5fddd8a9d402ab9951071d009f43aa9161491dc009fa5b3131618eac00b10088b8e308fe000ab50490de1ae1ae00af3d75ab4ffcd0f00a991b33290d0edf00ad5758ccad37a2600a786479958890b600ab3434231c4aee100a5245ac27228fc200a76be889725243a009fe1b25872e636d009f93de653e545a600972ed2610f0dd7f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨297,102050,0xa3d66bc2cefddca00a3e326abd1beec50000000000000000000a137573f77ed8e100a15fe482823cb3a00000000000000000009b0fdb251f819e2009bdae4f235cc58c00ad477e645e69ccd00a7a8928d56bef5e00ab92d55627c625000a5f8cb7fe452b0800a9b3db0e96d396700a3ec02ab79069d600a78f47be5d433a700a17ad9890fe863a00a3feaf718548a1f009d43422a7948745009d1d045bd136b69009395579de2b2100⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨355,102065,0xa137823741f1b870000000000000000000000000000000000009dbd31e6cb7aab800000000000000000000000000000000000097e1e9baa5ccd3a00a9a4e85dcbe163100a50edded6ee957600a9034da40847cca00a343196ce765fde00a71a59ebf7319ef00a13dbe2aeac808200a5058ece29f992a009dea25e1766183100a1523aaee9f604400997d1f305e80d93009976ade8107d454008fe312f6e5d660a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102186,0xa7133ad379ddfd800a15f0b04f49faab00a5527d79f6ce1e0009fa1d100858b70000a36eefb150194ba009d97e89c7a661e500a14ec00cc240011009b2f19a1befdddf009d9d6e2e7e1a0c900959a360b3bc87a40095c2968cb4da798008be4fbd49382f84⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102824,0x99e5f76304cd0aa0099f3c900e26365e0099fd01d4ba494fc009731d01e03e2f5d00975b26fa189d22d00977285afabeeab9008fabac9da5bfc070091c22f2c6b6ec1900931c4c956ecc02400a364b2fb312d168009dc5d313eb55b1d00a1b2f011908dbd4009d0b337094d5426009fd0ebbe200a95b009b018e9f5882fea009d9df87e9b99c72009781358733143bf0099eaef57183c64a009341d9d6e1f79340093040a952cee37200897116836f52eb7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103041,0x972cea01168d7ff00973505f8a5f33c50000000000000000000938a6c1d760ba930093bdea36a3124ee00000000000000000008d12ca0033a325b008f1bdc7bf2f9bd5009fb419b2d92b350009b14b9e37a5582a009f0944224c3f1ca0099457e129202290009d1c42c6cddd17700973a93ec0cd3f76009b01f84630c0d340093df99369194ae700974563036bfac0d008f896ee8a65fa0a008de889feb25fe9900819fb53ab7486f1⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102882,0x936af880757de070000000000000000000000000000000000008fecec616c4ad4100000000000000000000000000000000000089353279056ef82009d00db70eacddae009745ce80bfc8452009b39003f4b4a1fb009580172ce6d47dc00994fee67f210f26009372aff1288cb9a00973010a4502b9db009112b12a30761af0093719925239f2ee008b5db366fa9454d0087269f346c2c31c007b3760797336582⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103339,0x992c7d412ed953200937c6b1e08f1a2900976b1f3a359f7cf0091bb821b61817a400957e06dbcc2e8ad008f9efc6640f7c8300934900debd8a9a4008d14f71d6f10351008f59de8a0c7c23700856cbe14c19e4fa007f1f978b52204d900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105390,0x8b7c4295af14a1d008b8f727bc945e00008b9a4f9dd9346ba00874dc6db46b3faf0087ac2483df89ff70087da99c88c63df6007bc2b0e9bc1cd8d008113905104475d50081793d49e1c608a009551cf6006634bb008fa82b96c8ca41e00938d60ecb7fc2e7008dde432d82847ae00918d398cf480c1a008ba1b69fce359f6008f369f6915ead380087f7f360980c293008b006a4f6b2f6d20081b5597333d60eb0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108143,0x87715edd8e4538000878294015df3fea0000000000000000000833d92384f209db008398da2e217ab8c000000000000000000077537ac8494e357007d1c271862f3ab800915f95d1c0822d9008bb4ac95284fa7b008f9204edc1cfff50089dd0b3421a91cc008d83f88984793ea00878dffa9f150ff7008b27df41afeecbe0083d11f5ac04bd940087089a8f4b5a828007dc2fb2642108e40000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110052,0x8367ca7909868910000000000000000000000000000000000007f52615ae3ed6a8000000000000000000000000000000000000735e0f8f14c4797008d59b892af5e0710087aa2ed7746ca96008b84748639e70640085c9202964e03910089701b4ee245715008375327c8b11930008715e75d145c464007fa54728bdc2f1e0081ff5601a15bf21007953b2b34c895000000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111331,0x89487b7b688ba47008392ea18a03018400876c584a7f6b8500081a9e26f037d5290085529d6b6d53ad5007f51e23ef7e39a00081ec765541f1220007b535b454bbfee0007d98b1f62bb0042006fa27d57e49e5720000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4328789033366309725158155348004529100870534169945822103915082008

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N70
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
