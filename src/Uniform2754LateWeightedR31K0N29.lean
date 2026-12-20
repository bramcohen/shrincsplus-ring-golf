import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,29,31⟩
def factors := Factors.ofNum 5476 10506 6188

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d549f515adbeea800d549f515adbeea800d549f515adbeea800d749f515adbeea800d749f515adbeea800d749f515adbeea800d949f515adbeea800d949f515adbeea800d949f515adbeea800d19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨688,65538,0xd5be28b3d97bdde00d5bee7174de7f770000000000000000000d71fc05d9a4e47e00d72254699f450100000000000000000000d73a88d8b96faa300d74e58ae3635ed300d9040881e47ad1700d3f98a0645abadb00d95b14182df22ea00d551833e59d80bf00d9ce8cdad01abb100d5bf68cd2b1e1aa00db32fe554180a4b00d723f74134e2d5100db8e11a40ac885900d75a78af624f7d500db9a2134d0ff9e600cf97692c6e961050000000000000000000d91c195a2cf7b6f00d91c936fa3172840000000000000000000d96e45a269655a300d971942013830480000000000000000000d98f9062234f03500d9a8f8dc9de407200d76bd53434a703d00d74219585c717e600d7e59561a08081800d7adf96c88f916c00d9436c4af0d564900d91ce69c693867300d9acb5735e14c2f00d973ad472e93fd900db14026cdc5ff3d00d9b885a81ec28fd00db08668770d503c00d1b625a4f797437⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨855,65538,0xd712db02928cc84000000000000000000000000000000000000d5dd7f8c586d1ac000000000000000000000000000000000000d3822c5a8b6cdfe00db1602ff04ea0d400d5fec642c1ce78f00db2cbeb8f81734700d7124a59f1e803700db3759dffe601a000d713c565b9305ec00db27c979e89a3d700d5e5be435fbeb8000d9b51048597151600d3d3d1afe0a9bdc00d3ac18322412da700cb5b28007ab0432000000000000000000000000000000000000d95e0251ae63879000000000000000000000000000000000000d92fc78af42dbae000000000000000000000000000000000000d5e7e5de4560dbc00d989bf8206252ec00d9457005ad3e96c00d9aa94a1dd082c300d95d6fb6d7e330100d9ba6795a87bfdd00d95f2ee9f6e133800d9a57ea09385e6d00d9351102017728600d9372128c94e40500d7284d9ba2a0bd800d3202e1b446cf6300cdac85bf542d573⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨544,69814,0xd986d021f12d34d00d930331e4603cfd00d9653a2269d3b3a00d9104dd19b9194600d92ce12bc266f6c00d7aed0a1522a07c00d7ba0e7c4f6634800d7122853c1230e700d5ccc209feb87c100d3519a096ad9a3000cf00cdd6d391f3800c90cbc813b01509⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨430,77954,0xd56226a7035e11600d569c5fe08c461100d56ec7939a3581300d33878d2bcccaf700d35f3d52be0df5e00d375542afd2e20d38cb3255c8dd0347600cf0a92e582309b200cf7314b02dd904600dba1351453fae6600d75dbdba2a987ee00db51582d8daeff000d713d5a31c5028300d9eaba91a1c9adc00d57230b61a447f500d92e2595244baf000d3835887945478c00d5f7a44a901ea3700cfb30a3b3b0f70000cd5f65edfbda25a00c50ab8a1903172b00d5632cf5c8006dd00d56acc4ccd66bd800d56fcde25ed7dda00d339ba44c0ef65300d3607ec4c230abb00d376959d0150d6a38cb3fd6e8f4c0b6800cf0c9935348ea0b00cf751affe03709e00db2cc6be4c3c08400d75e9682694d56e00d9e8a1e2be3b6ab00d71487615732d4b00d964d176d93e09300d5733704dee6dbc00d7ba517c802a2c800d38499f998772e800d5743b4a00c02bd00cfb5108aed6d75900cbf122c5992b55700c50dfa86a863e5c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨662,83728,0xd30409f3a1b61ab00d3099671423be700000000000000000000cfac762bf61232f00cfdf5f9f3ffb93f0000000000000000000c7c37f467188b3400cb3b0288c1c680500d9722c9739036db00d52e014cb66630c00d91610da8b2e49800d3b90763881903a00d7746e0fa2d97a200d30d6e8d9a80ccc00d5a64620f308c0500d1008cf35856fa600d346fd8e2057bce00cbe32c9c5ee841100c98582c0f8ee26900c1252332a70f11e0000000000000000000d305a0073f40d0600d30b2f8d4d69fa00000000000000000000cfafce01da1cef100cfe2d13a5eeab4f0000000000000000000c7d4f6a099dee0600cb3f2574427abe200d90c3370e71c53f00d52f92af761f5ac00d794f7715a9c37200d3bb6d9fd6fdf5c00d71032d77bdea3b00d30f09ba9f6192b00d5368001b2505ec00d1024dee169b3f200d1e484a810f810a00cbe7b13cb1a259000c920513ca31b60f00c127a0b9d3e738b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨704,87406,0xcf5f431e8ae56e4000000000000000000000000000000000000cd19397b4a714e7000000000000000000000000000000000000c568da6e799653800d716eabc604132800d1bf79cf2720e9000d590a87a95f07a000d13795150a8aaa100d3fcb1807ea532c00cf65903348961d100d30e5136ccae3db00cd3666342d7c7fe00cf79a8901b060d300c7adc4f2b5aa87600c5ab0518963500600bd02d53abed4b77000000000000000000000000000000000000cf62a03c255c524000000000000000000000000000000000000cd1c7d52be3e341000000000000000000000000000000000000c57601588eaab9300d59563712b677f200d1c3309cce9d30900d524bd3a28e6b4400d13a4b354b1cc6d00d37518495ba918900cf68f4eb1fbed8b00d18f218d5e1266000cd39c910e1a926b00cf1959ff7d90acc00c7b4e8a6dee960200c53fe2579c16c2900bd071062f2ea1c9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨771,90292,0xd3133946d3510ec00cf2eaf7c60b94bc00d17f7d6fe29453500cd9507b3957361400cfd0e12b017309000cbb432b1289a67400cdccec05e092dd900c94ea18e4c67e2000cb16f0e1469d5fd00c31e138c068b5cc00c127ad4b21d6a1100b75e4e9fc3caddc⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨654,93318,0xc7b8dcd5e2ac5e200c7c84c478e9316d00c7d26f79957800b00c3e4b0270065bc600c521a9b7d7e464d00c53c9fe7f3dee1900bb5515499ac99d000bde6224f75da55300bf4b9fbcc32948900cfd8c7116b8932500cb714dc9670497c00cf3af1dbb31e84700c9d85260ac3a75c00cd66a5dd3619a9b00c7d957906f01a1c00cb423c1fb5b114300c54dbbc97a459a700c73defd1a52b5d100bf81d25282fb7d800bd4281a31c1c62100b3c021e9a64a01300c7bc989292c85b200c7cc08043eaf13c00c7d62b364593fdb00c3eb0c18ceb242f00c524d7b0bf0aa8200c53fcde0db0524e38bb71cd7f4a10fd900bdef95ff4618bd300bf505994ab487c900cfdfbdf514148f400cb73c692e3c5d5a00cf41c7a6c85974c00c9db9b1bffb254d00cd709b80de685d000c7dd134d1f1d9eb00cb4f56119b227eb00c550e9c2616bddb00c756918ac1d34de00bf868c2a6b1ab1800bd55f22f326e65400b3cbe5150267ecd⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨596,95938,0xc3d1e3308a3e5bb00c3e1f8850ce91c20000000000000000000c104785da4b4f0a00c13776dba5efd7a0000000000000000000b7fd65db90abd3300bb2b3699c972ce700cd0a0052b126f7c00c79acc0f2ed6e8b00cb587d3ae2abdd300c5fdca9f979af0500c97c9c09effa61000c3ed2fce3120b9500c751d89bed2d9f900c1598eb7ea3118f00c36ff06d7ae006800bbbcf34a04f6a1700b989db2211be7d200b1047a67258b7df0000000000000000000c3e30d52a76b07d00c3f338c11c164a20000000000000000000c112b5f821b759f00c145f5b7d00e5bb0000000000000000038b94b23fc5a2b35400bb458b81357c9e100cfda23b36564c5b00c7a6ecb90af1b9400cf33055c03147bd00c706c53b22efeef00cd5336713b487da00c3fe7f18f8b064800cb2d19b4b799b1200c16836fce70542700c747eb9f128ab8c00bbd82c426ba6eef00bd5f04b495206d300b12a4fe345482f3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1307,97241,0xbff51bd713b3437000000000000000000000000000000000000bd33fca8331c3e1000000000000000000000000000000000000b58ababa4fddda000c91cbf71cdfbe3000c3b53f3921b288b00c76c5683b36ed6300c30c31fe732f20a00c58efe0e9c173ec00c1016b3b00f836500c36341a1040f5ee00bd65d95c54dbdbc00bf91122f7c945ae00b79f47f9706cd8a00b59f7f4d9047e6b00abe89809d84096a000000000000000000000000000000000000c10c38ac8001b93000000000000000000000000000000000000bd52fa4ec1b3b3e000000000000000000000000000000000000b710342b362a0eb00cbfb8dfe8a790b500c3cdbff9653344500cb44b5fad062bff00c31c41dd35f68f500c963989cb54d17800c1133cfd0fb726e00c73c9df5a8c652f00bd85bf53777e4a900c36572dd225f98200b7e3e9333d58bc700b9724e4cf89e94b00ad550c2fd31713c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1514,97786,0xc90a6f254dca2e100bff2cac7720d31c00c752f2a43e32cb700bf324a7668c9ff800c570369a261471400bd27462aba2f5aa00c3422148500f02800b993c1dfb3690b900bf58c249e5f4be000b3abd18872ead0300b558d18d4cab47900a92ea675249e155⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨890,121381,0xbb2cfd44a89896a00bb39790e657558c00bb41abf55a7b0be00b70a7914c41b74d00b73d7ef756920ec00b75a9173376b38638ad6eea4ccc1efd400afe309674f3573200b14a0b82f326dd200c587d554598f62b00bfbc12beb02e65000c3919bca1fa065900bdb290be492c1c500c15bb61c89c1a7400bb4741ed290651d00bde33e55df1298700b76d042ef7fe61100b9932e65fc8d84200b1803956f6a620100af7c135819a4cee00a5646898153380a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨280,118139,0xb72ee9ae160c4fc00b73aa2b041765a00000000000000000000b320b9db5311c2b00b358201c9e43cae0000000000000000000a9e09c4fc944b4e00ad1f1675944968300c16becdf408869f00bb98b195bfda15500bf7f302a29231ca00b99bae6efc17e9a00bd57bacc8a819e200b742d4c6c8d1ed500b9f90e16b40042300b37d265ca1065ac00b5db1e81b9e9caa00adb07fa4abf580e00ab89643cc3eedb600a17ff30539ce5b1⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨312,116114,0xb341c1ac727219a000000000000000000000000000000000000af54661625ab727000000000000000000000000000000000000a7635af1bda495d00bd62ad9b149a7ca00b78ea3957e18c9700bb7c9ca6a09ac1900b59a3e53e9124ea00b95e47bd78094e500b34b2f86bd2131c00b7091f127a7aad700af8adc7517bcf9d00b301d8e4dea9a0900a984ad2ae899eba00a7a24c790cff88e009d57854d8bffbe7⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨346,115155,0xb9696db1d8835e800b394a6d3ed59b5b00b786b91991b65f900b1a36cb353f858c00b569255cae8f24d00af52963d576a24c00b30db06c5744c1600ab7c3cfb0713a1c00ade9e9e4d0f59d600a505de624c8568100a37cfbaddbae88a0097d000985442b3b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨306,115877,0xab34296f59e7bd800ab4024a2dc1b85100ab48031610c818200a70ce214d1bea7800a742a6b36e3e3f500a7614997e59ea15389d27104e52da2fb009fb2a36d8a4a41600a12a61eba04af9700b5763c73dcb18fe00af9e71016819af300b39062b8f8ddacd00ada7a298e82ea0d00b169db97b7c5d3d00ab4d5f847b0617e00af017f41c1cfa3d00a774ba6962956ea00a9993afb7523dbe00a15bfe71884b14b009f3add6a7ca1c6d0095306e3051fddbd⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨251,116932,0xa73701235416d8300a742b38da284a460000000000000000000a31a169caaa823900a353831be5f1742000000000000000000099ad031548b0a98009d05d1810bb5d6d00b17ba77569e3a7100ab9fc4a33656c5300af92ecc129c5f8700a9a5d79dc58f7b800ad6ad2e4983099400a74adefef0a8d2700ab06c0e61021eec00a379ebf8933fc3200a5d353f0949f4b7009d8a3f302e1b4b3009b7259e33b7ee7700915bd9a03386f84⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨275,117223,0xa345a2e7d2b3aed0000000000000000000000000000000000009f475e7e80f7a9d0000000000000000000000000000000000009746833dae3b4f500ad8034f4fbf641000a7a1cc7cfef905000ab977c0f91af97b00a5a849b74d0888700a970a5009d708a200a34f2ec650f021300a70ef3732acea9f009f7ef27d65f151e00a1f6577815f2836009965ddf240f931f009793dcf2b1f967b008d3eea5e631734b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨300,117371,0xa988cebd1bfcb9100a3a824d74cf3de000a79ffd9f67eabdc00a1ae0fdf5f7d5bf00a57717f0e97a40b009f5179089d8272300a30f902c43fd753009b6c317e84ef07b009ddc657c2f876540093e8700481e2aac0093761dc5a7e73850087b8f824af38168⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨244,118428,0x9b2fd01c81cb1a3009b3bc138620fac6009b43990abb9bbb40097029305b25e43700973612d156d46900097536ac3b85039c388d221bf73902e06008f9cf3957416ed200911a134da7a14f300a592a6a8d213ba3009fae0ea58db562e00a3a534c0136cd4f009dad69f502c415a00a1734ae019af151009b48f0f5175c1ce009f0134847b2907900976609939c5313a00998f629248af25600914857d03bac146008f3dc57dd51bb3d00852eff54a9d130c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨193,119373,0x9731c223898e4f400973d56f55cb2edd00000000000000000009310aa4c683dcf0009347bfc47b86d0a000000000000000003889ae3174cc71ded008bf96b7e3ffbecd00a193743649c7a70009baaf365a0528dd009fa364ebf468cd00099a821649e4a162009d719f13fa1d1300097456e119796f1e009b06272eb5b65f300936c9738b3aa07a0095ca7a8019a4191008d78ee07904c11f008b7d333ab89dac700815f3e07cea74a8⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨222,119387,0x9340871650d5ae30000000000000000000000000000000000008f3e7176d88dfd00000000000000000000000000000000000008749cfffa79ba0c009d949e4f1f1ad8a0097aa3041d2b17b5009ba57517f533cb30095a90de14a96f3c0099768b43c078756009349f20a74fa2d900970edb8b59784c1008f73dcaa95bb4db0091f0974dea33b4700895cf66adefbc3b0087a27524c120034007d46a5aa425353a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,119250,0x999b9e07ef418a20093af7a7cb9cb1460097ad37d5081ab660091aedf8221be35700957d6b14557fdbb008f4d8376e122a84009310d4eb60c726d008b65356ad6cb3f9008ddc93db2b65c0e0083eecb52e8ea84a00837a1d942f125a30077ca9afc759546f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,119830,0x8b2aa5ae0265c72008b35f2197c0f150008b3d7c5ae9c09770085fd91c6800137c00872f80f7da9ba1e00874b0bb16958361007ba9013fe00bf79007f8754ed2b346b600810b14be7b5b38700959ca61a74647b0008faefa4e3941fca0093aa220bd37abe9008da8cf63b78190f009173740289b5307008b427aa17e1ed2d008dfdb29d05f33dd00875c5abb13b84a000898a3a60b898b1b00813860325932b8f007d5e5e709c865dd006dd6c5859379dd3⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,120407,0x872016966d07a2d00872b24547badfab000000000000000000081f28282840288d00832de279beafc1800000000000000000007745f3cdec58c84007b8783ccd7664e900918b62d2b84f506008b9b8ac10d23716008f969f91b04d8fe00899458c5bb25b37008d627c826e04658008732c36cd83a3e50089efa07505cd39200835084e4ceba4810085a30826b80cad5007d3a3046d112abe00739d3d1b5b7d6b9006547674f278816f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,120390,0x831d2a833e5853f0000000000000000000000000000000000007f0896ba235a8010000000000000000000000000000000000007341549f36ae5bf008d792b36ea5a53c00878897194a71a37008b84478b951ec7c0085826df8ec255bf0089539b6ded6b50d008325e06407c238b0085dd867e7d33cca007f3aebdb0f517ea0081969ea7ba0f9840077c765a7f634f850069651abb5cba08200000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,120608,0x89675bad423e128008375c2835249055008770942f1f82df400816deb79d2bf62900853ec8c257472eb007f109791d720d020081b055dc51e11ff007b05a1071f950f9007d43ea8acf77345006f7571d115836170000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,122324,0x799bcc0838ca19d0079b500ff06ce4ee0079c346af75f1e890073ef4d863159ba7007550cabfcd114ec00757cad74ed6a7ff0065cd7198a157ee6006b1a23601ffc658006b823d59fd9caeb00854e96a4e9d61cf007f59ddf88a216e000835013bac6e9426007d4973a39f4aa86008115a6b60ea78fd0079cd003c2eed6e2007d54ba7e61783ed0075986700f44e03100776333732c7a87f006bbfc8a57e957ca0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,124970,0x7551e037c63d4650075663100aa8fae300000000000000000006f66b3c5c25a5c6007103ebe6204576a0000000000000000000615b943854e5fe3006722ee9cf68c618008125a3de33b97d8007b2cb3781f8c0d6007f1fe67bcd784c4007916907b65270ca007bcc43103b1b59b007573a25a359701200791200c96ab297e00713580a48fef0df007330f984907ef9d0067cdbd9a911c58d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,127265,0x711414374e4e3c10000000000000000000000000000000000006b367d41799e8130000000000000000000000000000000000005d66699f8148c8e007be9e1e7cc4bc320075f1a0939dea1620079d6f41e952b2bc0073c2ed46df19f3400776f04557c03e9b00712228fc2919b620073aab0d11376314006bbe2a05fc464df006df7e33ecdda6b400635bcd78dfd913d0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,129286,0x778812ae28104ad00718b785e21b254800757235344fc7c32006f5ee7655d33096007318c4397b8e159006bb104f31658a86006f388767b0c1fc500671556b79b831ce00696994b57f112190059ac7959960f31a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4209225545276349198114199166852366819820593541703072328190014

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
