import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,56,29⟩
def factors := Factors.ofNum 4291 5303 4473

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d34d1917bca7bb9000000000000000000000000000000000000d54d1917bca7bb9000000000000000000000000000000000000d74d1917bca7bb900cfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨62,65538,0xd57bc0d545651e500d54dd210b5d956100d5fad29320a4f2a00d5bda1428a75d0c00d751b0115b4bf0000d7276caa1443ebe00d7c03b13db80b4000d7821fbecdcd1a700d9221037c56ca9900d7cd608fbac0f9900d91eddc5683132100d1d537a31ec09c0⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨51,65538,0xd77a944d8e5cfb100d77d315a600405b00d77ee8c417405c800d73d82df264be1c00d74b294b051e73000d752f05dde0808700d1e4b77ef87372200d3f98106356b7f600d54429cd507a46000db7f62a43b009ef00d76048c29ae6a5300db9fd0e90d781c100d77b807dcac62c800dbb0a409c7a3dda00d780142294ae0d500db9f6358980b44500d757dfd4a1c194600db3d8e96fda4cce00d56fde1a8343fe200d5edc08dbc8f77700cd6ef90485d885100d776d513d2d26dc00d7797220a47978700d77b298a5bb5cf300d739e80b8cb30c100d7478e776b859d500d74f558a446f32c00d1ce60c35045c3a00d3ee55a86154a8200d53e941e666eda700d9120bb8996dd5000d75d074cf65b3be00d929a52c989cffa00d777ee9d745cbe600d9363327d18f35600d77c54e8d92380000d92a9e8424abcc400d75445010828bec00d7c83c120adfdda00d56a486b993892900d34faff4e09703900cd5a733e8386837⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨57,69298,0xd5fc0a47076fdbf00d700753e3b3bf6b0000000000000000000d53d8da7a32412000d54ed56b47a843e0000000000000000000cfbeeae7e3804cd00d1806e9299ff99000db91a91a93665be00d75f6542cbd870f00db71dfcfd1be33600d73e7f52b556cdf00db3c3bd6052036f00d702213e0f3f84c00d9de25c9fda400900d55a0c9d2f50d9400d90cca5614560fa00d30053272c3d16c00d300fc384b3536c00c9cf0146de54ba60000000000000000000d5ef8ad55b9e47e00d5f45ff37e3ebd70000000000000000000d53260bd8c6d45300d54383834f522d20000000000000000000cf7aec9011132d900d15cb708cdedb6600d921f838a43f69800d7586f50748b71000d90bd93095b574d00d737c431e2d414100d7cb619bad95db800d5f7b064c125b1100d75ccb7683a17b600d54ea33bf7b766000d588f4734399fa200d1dbe14278ce4e400cf6e6d7e500801300c93bf6f7e63b047⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨53,76932,0xd3f17fa6544b685000000000000000000000000000000000000d30d68516025829000000000000000000000000000000000000cda6b33ab786acb00db067e1806ddac200d5baee00c84357600d9b1c469ffd6f1300d5660f98920267b00d946b6e901620da00d3f6781894dc6af00d7ab06c2ad4edae00d31bb02c88008d500d5907d2bb262f7200cf4339210dd4ad000cf5283ae3fe7e2700c708dff8da557df000000000000000000000000000000000000d3d6fbae571071b000000000000000000000000000000000000d1efe3c3848e0cc000000000000000000000000000000000000cd44414c476fcb100d77da5b12af766300d5aa76999d286ef00d73c9e7da2b9b1200d556e51d2c00f4200d5de8d7c34b8ba800d3dbd8b893ca91800d53a55bab34d23000d305e3afd09deca00d327e119837f36100cf0dd36c3802ba400cbe90819c22c44b00c5540453146bacd⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨185,82633,0xd5748dd48c8b4b700d388faa03f9a0d300d5200dd77b09cbd00d323423ef9a288800d3900bde8487f8900d16a04251ae021900d1db3952d53c84e00cf56bd55310b67200cf85c24e8091f1400cb03c66030c50f800c915b8178048f9d00c1424cd151d2b62⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨346,87129,0xcdc71060552555f00cdd3dfd1d9d096600cddc49aa147dbf000cb3fa7825e46ec500cb701eadd1112b900cb8bbc1d714854500c3715dd1714033700c5db063599087a600c73ded62d15cd3600d57ad95122c036f00d13026938541f2c00d51050a3e7e7f4200cfa72aa659da3f400d357c2c9d1c572200cde20510766830700d165380be7940e200cb9d422028b5af700cdd6e6233434b3e00c76f245c8bd678d00c5cb6dcbaa4b92e00bd6a3151c77156500cdc82ad1a98d71c00cdd4fa432e38b2400cddd641b68e5daf00cb40c00b9eb5aef00cb713737117fee200cb8cd4a6b1b716e6ec378fc553b4772500c5dd8f4e20eeb7600c73f31ef154ff2000d3ec7d415f4f7ec00d130c6d2aefdf4d00d36404ac38687cf00cfa80d5b74ec64000d1c38cc3edb24a600cde31f81cad04c700cfd971b8f818b3800cb9e5aa9692472100cd3daeb3352c40e00c77068e8cfc997600c525222c413ba6400bd6ecd4aad938b5⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨414,90304,0xcb22950b1c6c37f00cb2a49905cddb340000000000000000000c7a0a5b7efa76ac00c7da9ab457643c40000000000000000000c13302708b1108b00c33c5ca01ba233f00d30580317e8381200cd9de54c65dec3c00d16ac14f5ec1de900cd1579e0c745a1900cfb9910c6eec27900cb2fa4e3d3cab9e00cdc1b6b9a16395800c9009436e52474200cb364903731d7c200c3c3dd939a1180000c319bb64f8cb7c300b9bdce57b6076200000000000000000000cb23dff4832540500cb2b97bdcaae3790000000000000000000c7a2afec2bff55000c7dcbb663359cee0000000000000000000c131f79f3c3f74800c33dd74d784c09500d154ccd77fe47db00cd9fa1df122563800cfdb83f292b4ca300cd16a5cd81aa14d00cf2298526cef64a00cb30f54ad61afbf00cd2a0af6bbed70900c901abb29d8b00500c99f888ec1faf1500c3c5956f17baaad00c17a68a66dc66bb00b99e35042161d53⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨468,91834,0xc7724aa76a6a654000000000000000000000000000000000000c5181dca9bae0f8000000000000000000000000000000000000bf0288b069dc5b200cf52109549680ca00cb09b5b14f022eb00cdcda12033ba51f00c95ec0fc77649a700cd14d99386551f700c779ee36c820bba00cb16c9f0c19027e00c5378501261963800c77afba6b10c49000bfd73801e34e98400bf4e3cb34e3d40f00b5d83e5f92e2de1000000000000000000000000000000000000c77475412ba20fc000000000000000000000000000000000000c51991eaacf0928000000000000000000000000000000000000bdffb61e0de96ad00cdb91b5b1d6436600cb0b5678e46ae0900cd2ee6455cd88ba00c960dcd6f6988c700cb6cac58d7fa1fa00c77c1f534a6eb2400c97197d0f904e7c00c5390e7c88db80400c5fb01d257d39a000bfd6b300bd2ed0200bdbdca09e7e341000b5acec0ea62cb07⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨546,92767,0xcde5bea70aa4c6e00c7533247cb5b4d000cd47ef105c0eb9b00c5ba1045369206900cb82b649be00f7200c3d1dc0419eab7500c9794b6e0b8534d00c169078d88c8e1100c5db0184ea35f2600bbac4eab00826fb00bd95f7491cf786c00b1a71954ff4885e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨771,94021,0xbff49e38047d8e700c1028d2e29c9db000c107f703b98662100bd358e3bfb8796600bd689b7fc16c09300bd85b2301323c1c00b58b5c4b38cd91a00b79e9c13958787400b91198fd4fb8fbd00c9077c7d20f53aa00c39a37311d693a600c75de80c84f867200c3061fe1d7dd4f500c591bcb21e276bd00c10ba72c937857400c377655de1645e500bd982796e5d66a300bfb258ebd58245100b93a2b5a57e4a1d00b793cab9e1938e400af504053d11d04500bff49e38047d8e700c1028d2e29c9db000c107f703b98662100bd358e3bfb8796600bd689b7fc16c09300bd85b2301323c1c00b58b5c4b38cd91a00b79e9c13958787400b91198fd4fb8fbd00c9077c7d20f53aa00c39a37311d693a600c75de80c84f867200c3061fe1d7dd4f500c591bcb21e276bd00c10ba72c937857400c377655de1645e500bd982796e5d66a300bfb258ebd58245100b93a2b5a57e4a1d00b793cab9e1938e400af504053d11d045⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,94924,0xbd24df59fd300a200bd2dce25051f8340000000000000000000b97f73f403f0ff200b9ba5357f2a4aaf0000000000000000000b327926dd97348d00b518297ce1ee34f00c533d095f0e240a00bfdd4b6726ae9cc00c3954747fbaf2fe00bf2e9174e23c35a00c1cf686382036e500bd340775a546cfd00bfb86a83970692300b9e18e13d23b20100bd184cfdbbf860700b58a0998148d20e00b5016811179553300ab8949f2bef3ce40000000000000000000bd24df59fd300a200bd2dce25051f8340000000000000000000b97f73f403f0ff200b9ba5357f2a4aaf0000000000000000000b327926dd97348d00b518297ce1ee34f00c533d095f0e240a00bfdd4b6726ae9cc00c3954747fbaf2fe00bf2e9174e23c35a00c1cf686382036e500bd340775a546cfd00bfb86a83970692300b9e18e13d23b20100bd184cfdbbf860700b58a0998148d20e00b5016811179553300ab8949f2bef3ce4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨476,94935,0xb96165bae8ae18c000000000000000000000000000000000000b5f9b2add0765a6000000000000000000000000000000000000afe2c2ebb52472200c164cc3a609564100bd149b515c19cae00bfd69bb8200a42800bb5fda2f31f3bd700bf0ede67b144b5900b9698f5ec07b25f00bd052269a3e0df500b71bbc8afe248a200b953d09e45a221e00b1a298b5590941300b1299261c3a8d3f00a7a3cb26c5a5c06000000000000000000000000000000000000b96165bae8ae18c000000000000000000000000000000000000b5f9b2add0765a6000000000000000000000000000000000000afe2c2ebb52472200c164cc3a609564100bd149b515c19cae00bfd69bb8200a42800bb5fda2f31f3bd700bf0ede67b144b5900b9698f5ec07b25f00bd052269a3e0df500b71bbc8afe248a200b953d09e45a221e00b1a298b5590941300b1299261c3a8d3f00a7a3cb26c5a5c06⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨584,94762,0xbda021b99b08dce00b942d9b5f36283700bd12cd650a8243900b79b1a4c4253fb700bb3bf4c08a3501e00b5a48fe32f67bad00b92cb85aab76be400b33c96641715e5900b5744b035e7515900ad81211b90625c300ad3d76a5d4eea6300a382582a71c6937⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨332,100810,0xb303334f93d85e800b30bc16e5741cb300b3115fd6dc971ec00af2d8862e88b80c00af5eaa07db3c81300af7aa899d035f1a6ea757ca369f17b7d00a97abb562d6837300a9f7a084dffe0c900bb67d21c7af032f00b5e93a4c08acb2100b9bd6c4d29325d900b52350ef018a6f500b7dc869bdbed27700b31533d1363f38600b59ff1323a13cab00af8c6c3fcfd740000b1c747e3dd86c9200ab22082fb73b6ee00a98bdf5ae1b427400a11078996ab402c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨296,101878,0xaf323e0c706e52100af3b80043d8aabb0000000000000000000ab7984a7f9b79da00abb27770d70243a0000000000000000000a515a5a283b729400a700e7ecb68496000b7aa379652e436200b31e2fa0ebb257000b7058b7cc2edb3d00b15255f53a17cac00b5172679a5d9ad800af41f356af57cdf00b1f0966943d449c00abd867914a0f3b600af292702041bca600a76b0fb29197a7d00a704d43d36764c4009d57f2078b999fe⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨360,102049,0xab763021d1768d5000000000000000000000000000000000000a7f5c79d9101bad000000000000000000000000000000000000a1c7e3d376e8c3300b3f9862a6bf597d00af50ca9877e70ff00b3364c73e31166b00ad8eefd42e5e8d600b14cf7856f3502700ab7eb0bca650f2a00af2ba89a1aef19c00a918ef8858d843300ab6ca31313e8a2900a3835818506b02e00a334fd6a5abd7020099767bd79e5c185⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨445,102228,0xb130773b076012000ab91e639f157f1400af74e839441c76200a9dacec21a00f4600ad8e2ca027654e700a7c3c67f6e31eec00ab604d182db1b5000a53cf9950205d5300a79687ba171415a009f6ea2d22c786e3009f4f6d942ff1111009565d1d911602a9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,103280,0xa3e6669d28af4c100a3f6632bb023e8900a5007185be7dd6300a116e068ebe2e2200a143b2e640fd00d00a15d3ce8344a0c06e994271b382738ab009b5d5523f624a40009bced3cd9a8b71c00ad7128b5e2a13ec00a7e01693841c86900abbe50ea094787800a717467660f136500a9d2ced882e3f1800a504052346312a300a78f4d7617f96cc00a16d71b136a871e00a3afc7b7db2b221009d0a24bfcede3e6009b8001a3c60bc2700930065ab0059d1f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨269,104095,0xa121a86a80cee4e00a12a54ca49549d800000000000000000009d614eccb9b7035009d9590b5d7488f000000000000000000009707f02cede9ac00097e0253f618db8700a9b53c14f7fcde600a5194e7c7a8d72c00a906bf699d2cd7900a345cbefaee716500a712fddac94439600a1305fc936c1a1800a3e0e8e4b30fcc4009db85e605d6dea100a11c9fbacbee0920099510691f0b4ed00097ff8d7882740d7008f471eec0f173e1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨331,104083,0x9d65429d80e7d3500000000000000000000000000000000000099da5d492b8d59d00000000000000000000000000000000000093b51e2324e48ae00a704644f32194dd00a14ce8537f4988400a5399b15dc5726f009f830796d87573000a34aa03ad0a8924009d6d44e7d0a4d0c00a1250736254ff1e009b08eda1d7daaeb009d60fccc529c06300956d68348b181e300953270382d57493008b69319376b980a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104138,0xa33bab81562b504009d9049ef6efd6a500a17bc2cc75b8e09009bd0b893be9bb61009f8eea200e4aff80099b3a761a768c8d009d5c19d4191c7e400972eba9d162495500998e99082cd564b0091618caa6b1bad900915099aac14cfe4008744ac06e084d35⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104781,0x95dee56f15e00cb0095eda7ac3b124320095f78114562ada7009316c8a143f799b0093401287bfaae4200935769e9d14da9e008b3e70dd09a95e8008d6aebe1d86610a008dd0faaa4edf7ce009f7bcf74fc7019f0099e06cd4acfe4c9009dc4ec144ea6069009913c64d04ac01f009bd4a94721b802e0095fe06d57ab713d00998df8ce417bb120093661526ae49c730095b0c1491b3ae9f008f08daba8a30688008d61daea2c01aa10083dad98a3eb97dc⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105024,0x931580d48e9d1f400931db7268f663ef00000000000000000008f50a69224fbd20008f820c2111772280000000000000000000877d1fb673733840089b3df46e8bc65f009bb1e9bfc258330009711b96eb517f21009b0223429bc6fd1009539ef3e876bca600990bed67ac1f04f00932359c3341f5990095d0f0ec1d45f27008fa269865ad1804009310646d6a070ef008b361a2aa08d93c008932f184d4473c1007b914782ea7147d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104802,0x8f3de4f4998e0130000000000000000000000000000000000008b947aea79a512f000000000000000000000000000000000000839e9be18e28cc20097e2042edb6c18f00932ffbac9aadd5e00971f7f02119b78e00915ddacb013e4aa00952b87e40b1d7a5008f454e3d50fbc730093047fd766cbf82008bc8a4b1d933665008f2a0f93d7d6041008707745c1a027e100811f75bc0d436970073f4d302d80d48c⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105076,0x950b130a5061a7f008f507861e66805100933cbfbec22aa75008d801a6c373fa12009144cf0f0b817d0008b5bf341f902e57008f0e4de6f8639c50087b926dd41cd6e3008b0d353dbbb1e93007fe62ff530d7b010077cd59fd9ee0ff700000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106903,0x873132ad00b5c11008741491ea6561e300874a64fefc87c660081f9172a917958f008347b2cec18313c00836cb2a37a5c88600772c606e6d01ba7007b6f50c8c8d3290007bf6d85ff938e2e00911e91ed9bd3a07008b666aa68346753008f4bb6a52406dad00898cca60c87b97e008d4418d4215d85d00875099e3a64fcfd0089ea744e6b20abf008384127c2d8d56a008578ff8316d915a007d237c17c05e6c90000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109499,0x831df08e085aa9800832c02fd23c9c1d00000000000000000007dca7a5c44fe621007f2cd34e3e680ae000000000000000000071c4834de8b62c600777ac3ab63dea5e008d1ea118069c1d1008762d66b1153aad008b431668564e96800857d4ab80771c4700893144aae044231008335584931e91c70085c303484640149007f58f017e5df72d008179eebd5bb696000792c91e8909709d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111360,0x7f0d31361585a3600000000000000000000000000000000000079da71f282578dc0000000000000000000000000000000000006dd29dff10befdf00890fcd32c611e4f00834e0a64f2bede100872d378525eff7200816092b6d65e0200085178cba266f7e0007f17de6ed91126400819945e4ffbba46007b2d300b6cbf547007d657666e3a5d0c0073c4cdd7413a1970000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112617,0x83f2befa7a16d7a007f30fb6918d18e8008310f16bf583414007d3d681ea652344007ff168c986f93f00079ea572a4e0a329007d5fda89ad095b90075d521ce5fa188a007919ff34923a34b006b16ea4150b44190000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 467476459429070788938076783662495931663161534053700107561481894

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
