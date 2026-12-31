import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR33K1N25

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,25,33⟩
def factors := Factors.ofNum 5547 10770 6270

private def p33 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d5523faa78f25a2000000000000000000000000000000000000d7523faa78f25a2000000000000000000000000000000000000d9523faa78f25a200d1a6cf95172ef0a00d1523faa78f25a200d3a6cf95172ef0a00d3523faa78f25a200d5a6cf95172ef0a00d5523faa78f25a200d7a6cf95172ef0a00d7523faa78f25a200d9a6cf95172ef0a00d9523faa78f25a200dba6cf95172ef0a00d9014856b0e6bd3⟩
private def g33 := p33.grid factors row 33 Table.last
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) (Suffix.last factors row) ck33

private def p32 : Recipe := ⟨793,65538,0xd772ea56e03e42100d748b731de4c4f400d7ef0a1d928844d00d7b6ce993caae5d00d949bced1358aea00d922cf77e33b38100d9b5120c313ee5c00d97b71ebce768a100db193c8129fdb4300d9c14f9afd1104d00db0c3d82526152d00d17bbc235827e10⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨512,65538,0xd95ef46b4f604de00d961870510b0d1900d9633791e0249a300d91e4ffdedf7ec000d92bb9f7e50f55400d9335e99ec086f100d1d2a7814f26fb300d574ed5f4fdbe0f00d70001df3719c3a00dd68a031e70429200d94b37f1ef3942900dd85b88a9510d3600d963514ce93fa2a00dd92aad905c706100d9645e4365cafc800dd7ce697b97457d00d9383835d943c9a00dd161c99a725e2300d72a9191de642b000d57ffe944ae8e0500cbc832f31c9b58100d9604bfa667f9d200d962de9427d020c00d9648f20f743e9700d91f9de07be02f700d92d07da72f798d00d934ac7c79f0b2800d1e27abe47b4c7f00d578e22e8dff54200d701fc46d62b7d300dd05ce2bb2acbfa00d94c5541afc1e7a00dd1b5bc08705b5500d9649223cc67bb900dd254e32e334f3c00d965b5d27cea4bd00dd164a846b12c0d00d9398618672c0d100db9661757eee12100d72c8bf97d75e4b00d50957dcc42b30000cbd678a20df6e08⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨362,69901,0xd7a9f8e96fe99da00d7ae855be88bbd30000000000000000000d5efd1b45e2f6de00d707dc4cc3aafec0000000000000000000cf4fe41ca56f2c400d1bcb54cc79c81d00dd60bc294a2673900d933b4fb09dfd4100dd40c8fe421dae800d912f2ac323d68200dd0c87dde2805f400d7b1a43437c682f00db86856f03bef8700d7123a6f3804cec00d99070e5c5391b900d34ff7fc3c93e2600d12e864ef805cea00c7ad280abad69ee0000000000000000000d7ad92317bc43e500d7b2229ce2cb81f0000000000000000000d5f4cb85c9b503600d70a6697be096aa0000000000000000000cf5c178af70eb2600d1c406fa5a4817e00dd02bf8926d2b6b00d935f8cdf91a4bd00dbd83ae8764951400d9151368b1ad37700db8ca6864dc97ce00d7b5442a061ab4b00db21e2191335b6900d714cd38623626500d92a4a3470ed7ff00d35400494103b0a00cfb7637aa0ec30a00c7a3dd19c278936⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨378,78080,0xd56d020c3108f00000000000000000000000000000000000000d3630bc1ec34ff9000000000000000000000000000000000000cd0b663615e80a100dba243d8672122a00d75ea9244204f4700db51ba158f8f26200d7142246e77151c00d9ea56fb12ca77900d571445b75cdf2900d92cc69a357a98000d37b1c212f0001400d5e9aff294f9dc400cf31a964059184b00cd379245824e62200c3723e02bcf2a3b000000000000000000000000000000000000d571c5481b48c23000000000000000000000000000000000000d3682d379ab897e000000000000000000000000000000000000cd1338039def14800db3526d749117bb00d762c80ead33b6d00d9f58d47b11b59000d71782beedb16c900d96d8b32d64c09c00d5760fa33c7135800d7c34f12792259200d380679993b28b200d571ce91502d9b000cf36d57b195c33800cbce97def53932800c370a627cf42976⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨636,84331,0xd90ee033a082c2d00d52d0c5fdec700600d794c63470d90a100d3b1d399ab4b57600d70a14f0a9f64be00d3004f8bbe60d3f00d51fb9d739d6c8700cfb6296f7acc75800d17c7ad69069f3e00c99b4a723df5e5700c79574617afeb1800bde3fd99daa2f16⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨690,89519,0xcf164b61831de0800cf1f5d41a43ad9900cf255232a52d0a000cb42acb79f640ca00cb80a22c2a84aff00cba3efd0366225630c1aa4caf17588be00c54f85ea2e9d47600c5ced75167b796c00d707affef3efb2a00d1a3040078b37ec00d56eac4bc30174c00d1186ea8d79e45800d3b6db904cb3e4200cf2961215569fc600d19f676ced93a4d00cbba56c6af261fe00cdaf712f88e048600c70e61604222e9e00c3947a979eaa5b800bb16da78eace5d400cf1863962eeca3500cf21757650099c600cf276a6750fbcce00cb467ad7e712da000cb84704c72337d500cba7bdf07e10f2d30c1d094b8255b7ae00c555a92c0aa8f4d00c5d4fa9343c344400d70f9c4b74437d700d1a57e6e30433a100d57c29c8c97cbb800d11a2b6b2aba16a00d3c9af61f264c6e00cf2b79560138bf400d1b684df17936a800cbbe24e6f6d4ed600cdd7268d1d886d500c71173013028c0a00c3afe179f21414600bb1e3dbb75fa928⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨736,93578,0xcb2eb40747fac7c00cb38994bbd6fd0a0000000000000000000c75d53f47be920000c7a087328dc164d0000000000000000000bf2e9c60edcbb5500c18f4a5a7d53adc00d341558e93abaaa00cdf57014aa9c65500d1aad7fdc52480b00cd3fa20c910e1eb00cfe585667e6120800cb3f7e144bb6f5e00cdbbcfbac69682100c7cd710eddad76800c9f1aee243310aa00c32f1840584275b00bfc7980955c0c9700b73803501fe021b0000000000000000000cb3384e122a9f5b00cb3d768bec0e63b0000000000000000000c7655d01310289f00c7a8de57e0883700000000000000000000bf5149cfd8bf7ad00c19e618d878bae900d34c07e778126f300cdfbd43e09a83fe00d1bc184384e241600cd43f4a062619cb00cffbdae1ddfdb0400cb4463c7204dc4f00cdd4d9fc30bf22e00c7d5f9c2c9540bc00cb0c2a4e210419100c33737f2f68b66b00bfe6e9e6508168900b7451cba8f4f6c5⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨779,95819,0xc749860a7b1a05a000000000000000000000000000000000000c39adf0f6707445000000000000000000000000000000000000bbd1be3770761f700cf675fab0a3566300cb15a38c0261dd200cdd2b1e182cfd3200c959f851391932e00cd03d191def4ca200c752393dbf60e7f00c9d5d9f4c3c961100c3dce3990dda1e900c70bb05a54b02b400bf0e98468c0837f00bbe7c4fe40da7a000b3166c025b91747000000000000000000000000000000000000c751e89d2d5d701000000000000000000000000000000000000c3a90a286552904000000000000000000000000000000000000bd048d13df9d1f400cf73f672126bdc700cb1b633ef08844c00cde659f9657994500c9619dc5933d09000cd101028964d7ca00c75ab429d05086c00c9f02c387a86e0c00c3ebaf69d733ab900c71f140a192808a00bf1cccf5351c9eb00bd05057d640978c00b32a50c34eeefed⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1008,96999,0xcf5e1139c1c6e2300c7356122d8d822200cdc0cc69db947ba00c57d43ece27b8a100cbeb34b577f11bd00c36ec2248a39aee00c9af3d59b402d3e00bfe8b03beb0fd4d00c5c75cbb66e509d00b998db7afe0cf9300bb89b4e24ad547300adca51b3a300c31⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨1528,98072,0xbf50f057d5d455b00bf5deabec10ed2800bf6670cdc2f29d500bb5edee91a5176200bba3f96d3ccbc1200bbcb593dd097f2100b3100df7bbd079a00b55c4dfd0a1141300b5dade8c54d40ff00c7a65ce923d996400c34321ac56fb1bb00c70b141b92fd1df00c186a2332ea967f00c51daeb064f69df00bf6c3f6cf97205200c1e1eb01559815a00bbe45587cc58aa500bdcab859968538500b71429faeddb29500b3dfc7d9d97cfb500ab28991a699282500bf50f057d5d455b00bf5deabec10ed2800bf6670cdc2f29d500bb5edee91a5176200bba3f96d3ccbc1200bbcb593dd097f2100b3100df7bbd079a00b55c4dfd0a1141300b5dade8c54d40ff00c7a65ce923d996400c34321ac56fb1bb00c70b141b92fd1df00c186a2332ea967f00c51daeb064f69df00bf6c3f6cf97205200c1e1eb01559815a00bbe45587cc58aa500bdcab859968538500b71429faeddb29500b3dfc7d9d97cfb500ab28991a6992825⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨636,98943,0xbb562271cd31c0900bb62e0934417cc70000000000000000000b7738b137209ebe00b7bdc52021bed260000000000000000000af5dea1b21c175900b1a058ec992f8f400c3ab8261fad6efb00bf45d02c482b43700c30c3f6716bb50500bd8713d29dd33f200c11e0cdc72d6dd500bb6bc6af3e8f9dc00bdec0f090f271ca00b7ef677a21977ca00bb0631cae740d2900b338672767b199100aff28950072905700a74257f736bd6950000000000000000000bb562271cd31c0900bb62e0934417cc70000000000000000000b7738b137209ebe00b7bdc52021bed260000000000000000000af5dea1b21c175900b1a058ec992f8f400c3ab8261fad6efb00bf45d02c482b43700c30c3f6716bb50500bd8713d29dd33f200c11e0cdc72d6dd500bb6bc6af3e8f9dc00bdec0f090f271ca00b7ef677a21977ca00bb0631cae740d2900b338672767b199100aff28950072905700a74257f736bd695⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨680,98966,0xb767a633b439fab000000000000000000000000000000000000b3b07461a7657e9000000000000000000000000000000000000ad037c8d502580a00bfada4f7f2a1fff00bb4767894fb47d700bf0e06f95aa4e4c00b98a3de735899a600bd21ecb4123806100b77219f981e670e00b9fb074b79c36d700b3f8a5b15018ce000b718d43455d4d3400af1a6943c4782d000ad072b2c54cd78b00a3226dcece7673a000000000000000000000000000000000000b767a633b439fab000000000000000000000000000000000000b3b07461a7657e9000000000000000000000000000000000000ad037c8d502580a00bfada4f7f2a1fff00bb4767894fb47d700bf0e06f95aa4e4c00b98a3de735899a600bd21ecb4123806100b77219f981e670e00b9fb074b79c36d700b3f8a5b15018ce000b718d43455d4d3400af1a6943c4782d000ad072b2c54cd78b00a3226dcece7673a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨790,98794,0xbbb229435ffd63d00b74b17cd202057100bb113c6629f5e5600b58f20d40a25e6a00b9250cecb9b75ae00b374c859b8f2b5800b5f9590283ffe0c00afdff5c7b16170600b3080c0a5c48eda00a97e61b7d917a1100a7d4b1d78a3439f009d9ee26ad99a93b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨396,124751,0xb17465e963e72b700b184c7907bf4c0c00b18f89d5e62befd00ad25b6ac9fe3cff00ad63f307e72407d00ad876911fd86b2e30a31470e645ab92d00a5a6bb3e0ca221300a723842448490e500bd1263e5b7ec04900b72d5d7de2f6ad300bb10b095e7e20ce00b51cebaf609b64a00b7c49441476572d00b196de4d52024f400b526e5dfc879d8000ad9de9ab26879fe00afaa060c2ed6c1400a75491a5a6065e200a515e60b7b83bb60099ffdfe6f38b727⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨280,121464,0xad5c35fe6a1ae4400ad6b126a3deb6a40000000000000000000a92377cd395b1bb00a96487f4076da8400000000000000000009f7f0ffc45a9d9a00a1f14a2e5ff4fa500b7d8c916ceff79000b3044cd2b7802ec00b5e23cab4aa473a00aff9b23c7857e1a00b39d0b7886416a600ad75789306d806500b11b3aa57107e5e00a990193f7db3d4b00abd4c1c07fefc4300a37aebcea24742700a133c24cf95301600971cfb2009ec265⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨314,119621,0xa9583a32b7fa510000000000000000000000000000000000000a544ab510e5ce4c0000000000000000000000000000000000009d1bfb8ef520d2400b3adb864f28378800add9375048e20fe00b1bdbe19e6bbf2700abd48b69fe2a5a700af86f46badba24400a9639de652ba8d700ad14e3152dca98400a582358729be2bb00a7e685910d3656b009f4c88bc0197472009d43cf1321dacc70091f52590b3e36cc⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨352,118663,0xaf96f1c46dc398800a9be5d2305dbe8c00ada968e4b826ef400a7bd92fa77e356400ab77b64ebd484f600a553909b78c59e200a9087a6c892396500a15d4aff5d29f9100a3bba9f04f3b8d900999f2e344e2a5ab00991d7eea34f65c4008d33e0d45b8ffed⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨305,119175,0xa121dc62af1cd7a00a12de0723b32b0500a135c4b70517364009bd57e80c11bbbb009d1c23a7461364e009d384842d9a68573091b183055ff32a9009551b8221c4f4ed0095d23dc7c97a0c200ab890cadae5f5bf00a5aabc17629ef4d00a997a8bb3f6543b00a3a55b0087976e600a7617bffb80e22200a13b251c4719c6a00a3dcef5b5cfe7e1009d4a240bfe30ce9009f5d966ccee16fe00971072ee605ac430093b8aac9b9bf0080089976e237f4d9fd⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨246,119884,0x9d16b2a1181e990009d21fc153a4709e000000000000000000097d578be4cb444f00991e8100ce596d000000000000000000008f32ca3fe19d42300918e5db0a103a0b00a776d27f7731a6500a192f7418cd880000a583160bb612da3009f8cb3fa2d6c0de00a35057b81589b68009d29e02a0c35f57009fd1a0efcef329a0099412a0c17ab225009b81ded7393c9fa00932f84cdadacedf008ffc6d6a8531a6f0085ca16390b73e6d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨278,119849,0x991793ceafb865f0000000000000000000000000000000000009506f64c3442ea50000000000000000000000000000000000008bca1ac9af8b2a100a3674c4e42ecfaa009d8011cd3adeeaa00a173eccfbbe1123009b7bba8b2196c91009f45f554f4dbe6c00992073ae32d30f9009bcc3bd8a9cb366009538121a1db1c78009792095c5155d65008f0b2e8cc64970e008d0da3a3554149f008195b1d1297d6e5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨312,119764,0x9f5df1e62cbab33009973b8e86650443009d6a7807b63bd3c00976fce9b19d1a45009b3d7c252f436b30095165b9f65ce5eb0097baf1b0da24bce00911c24e3444ddf40093701df650f5e94008950a770bdea6ea0087df5d03fd03405007bfa6becc0c382c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨252,120692,0x8fdf25ebfd9bef7008ff2d91db8fe43f008fffc957837f230008b80a0a19e29b11008bd0fca89175d9d008bfec651a22057e308168d777d5f376a0085142cd3ba93fdb00857c6385751038f009b57232035088930095689b33f870c3600995f7c8013b7ac800935fc5cce7a46a100972d45a7c906baa0091044cf8335e2a6009391f9a38f38ccc008d0dea3b6cc3aee008f241a32dd896d40085bc2b1aaf30a070083789d9e27352810079556a19c5a8c5f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨200,121563,0x8bcf76ea88d12e0008be20f62dafc55e000000000000000000087835903bf18fa00087d7ca0f39c4dc400000000000000000307f0263106d591a500814843dd3393ee1009749c9e1868d43c0091576e9d41e8b2200954ff5eecad85a5008f4d9b58dc57f9e00932034eadd23bf4008bef0f1f692baac008f8a47464e9eda100890828b2c276462008b43fff584909200081f1e88d4ca757b007fb688fdb35c664007582312ff297807⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨235,121550,0x87d3722e0afdfcb00000000000000000000000000000000000083b4796860166a20000000000000000000000000000000000007b8359f8a1b01a400933da67a80f94fa008d493b4b6d37eb50091444ff600df1a6008b412616caa6957008f1898b320abd230087e22282f81b779008b879def7f28cd500850266fd925e5830087535af1fa6ad93007dbaa340b83ef5e007bd2d973c6ed5ec007158632ccd337b2⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,121422,0x8f367a9cada895f008940258cdb88fac008d3d4fc2becd9c3008738a8eb44b333e008b12837ddd55b390083d3ef1abf8f0ff00877ae5b733a5641007fda3bbf612888b008338dee5677906800791d2cb915a4e6700779431ca125bcc5006bb545637db9742⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,122035,0x7f9acad62bf20a2007faaa5070add686007fb5394295d6756007b51680b53ecb35007b921616c7793f6007bb6a6b19f9945800716a3a5deac81fd0073fdb9f325b79d70075512ef6926f539008b2f3126ca27485008537f89c57f3c9600893349e71f36ba600832d34e93c81e8000870561cb2bb37c3007fbc3abc8e09aaf00835b290e6889a42007bcda160fedb305007dfe874b7a0434f007585650b1aec07000733fce62de8c61100692be1fcfc91077⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,122342,0x7b89b23a39bc4f8007b9905683ba5b290000000000000000000774ca897d9d2b6c0077927734302f2b500000000000000000006d65165155820c400711453bbe8f0c4f00871dc279766e7e00081253f7c1a6132f008521121450963f2007f1afad556de42f0081edecb006afbe6007ba397b4bcec56d007f5114ca1969dc50077c067ef30d3ce0007b15b22db1ad3ba0071a226f5e80be0f006db8efa2f164254005da5050dd6b8412⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,121986,0x77816ceeec52c7500000000000000000000000000000000000073623e4d9204cad000000000000000000000000000000000000696cb9ba395d13e00830ac2a7ba17fe5007d11bd975925f3e00810eee030dd36d9007b09a3789abbf18007dd2d639d3b001100778d6acd4842bfb007b439d1bdca1dd70073a51a0e3a875a50077127d50906d84c006d44bd7c7dddc8300637d9a13840d09700551ec59beb7b2be⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,121796,0x7df4fb6f50295f5007901367cb30f69b007bfcfaa1cb91d300075f2e67ac8b34a60079b4763b58c0f81007370d31acf1fb99007727286914ac4d6006f64d3718f2b7590071c5b3627b1f4ae0065a88e7ba4c730200593c39b6dc786d900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,123012,0x6f1bc71de020940006f2cd4a2e8ccbe9006f367c6862f2bcd00696bcd2511c89ec0069e560770e255e3006b109d8792c7e84005d064cc72f14216006140c0de5d90ba40061b71a53fcf76d00079d0a36d43dfe060073db0c9b3be7d620077d0abab1786d490071c302be2ebc96e00757fea0acbc8d61006f3d109f65a89350071de096012c36ca006b23859166fa357006d14b06058c89000061fd11fde8585190000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,125005,0x69e343a4ad7fb610069ff05d306898eb000000000000000000065230c52fe59e950065931cc43d730870000000000000000000578b269ce72971d005d4ac0398d830d400759ba32942bcb96006fa1e7da3c4b47800739470785131fd4006d84e4e74d55a56007146c95a091d54d006b08b2ab1b4fb6d006d91ff558ff80830065d81c0f8aa5e1b0067fe72ac53aa32b005f0677fbb8534210000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,126516,0x65a0303933a817e000000000000000000000000000000000000611304458ec2d1d00000000000000000000000000000000000053977799efacfbb0071600332d5dbaa0006b637b2890a4963006f559e3f7802cb30069466f79e96c396006d103e369bbdd8d0065b3d00260afd7a00694cb15ec652c16006173916687b7e6d0063c3265738df77e00598b67b36eb34bf0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,127712,0x6d25834c5b11f900067272b1d5f3b53a006b19ce27c0c56c400650bb0fab8893cd0067b9c4ed8d3a91100615bf334aac00f5006505de564b72363005d032556352bf0f005f54554533326c9004fe71e1fe877b9d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling22 : ℕ := 8846247344157978103742920425540906894945344942708767220844
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 9848626035686713145568846378755848821318625953917192190276
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 10920258069386786055045946459664759972999203399113061113509
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 12063375758915912497134254892368365929353377900503860900955
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

#print axioms bound22
end Fast.ShareR33K1N25
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
