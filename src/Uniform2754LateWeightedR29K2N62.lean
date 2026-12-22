import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,62,29⟩
def factors := Factors.ofNum 4275 5201 4442

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d346b0ea93fffca000000000000000000000000000000000000d546b0ea93fffca000000000000000000000000000000000000d746b0ea93fffca00cf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨53,65538,0xd5774c458b7e30200d5496aa655e6bef00d5f4e3927dc104e00d5b7c411d2915ad00d74dc7370a27ba300d723961bc0f265a00d7bb3b3df4d872300d77d511de440bf600d91f41486d4c35800d7c8a6c14aeb4ba00d91e7e63912b6d400d306e56457aa6ec⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨44,65538,0xd77a6d7f9614a7500d77d01db340214800d77eb38f7848c1900d73f4d89bde473b00d74cc8746d2cd6000d75476bd75122c100d30b6affe29b79000d507ef21ec4cbdf00d54e9d2b9a8988100db7de6da7c1f99d00d75efaece7d393200db9e9452b16c6c400d77a7c92a0d41ae00dbb011b368453a800d77fdb0a48cbada00dba040b7b5f2ab400d759567964ef52300db4166daea8609300d579dedf3f417de00d71739edf73bd4500cdb37dfbc66dc5100d77625a9592195a00d778ba04f70f02d00d77a6bb93b55afe00d73b2d8d661a5f700d748a8781562c1d00d75056c11d4817e00d1fd11d8b3e7e5e00d5017e1827f8fae00d5482c21d635c4f00d90bb9583a71cea00d75b4192cb48ad700d92308609f9747f00d7766852324b20300d92fcc958d4c10600d77b93340bd89bf00d9256dc960cfd7000d755367d0d253e000d7c4b6aaaaa38e500d5736dd57aedbae00d3744f9b994e53900cd9921d8a32594f⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨50,69161,0xd70360a9f76e4a700d705cfb707c7a8c0000000000000000000d5491cab947820b00d55a684f4e1a7320000000000000000000d10152886639dbf00d1a4e36e4f3382e00db95f23195ceab500d76363f88f4550700db76e1ac5dea24d00d74327a1737f5a200db4207b2b23640800d7077af5d447ee600d9eb198d064ba4400d565a12aab410dc00d919906ef86ad2400d31331c2c85990d00d334f86bee48a2f00cb2847c91f559050000000000000000000d5f81c974a6754000d5fcee05c0696880000000000000000000d53bcc9a5bd2e2600d54cede9bf3eb4a0000000000000000000cfaec322c5a521c00d178f688c2c98d700d91f62f05528a4400d75b548f116f04200d90a3284aed170500d73b551a481072400d7caaaee2d2144700d7001df0bafca4500d75f3119270572100d5580be8c29b35c00d593672ecf3784300d1f93fc43f3bf9900cfaf8b644eb698000c9839c006b890d8⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨48,76671,0xd505626894f276f000000000000000000000000000000000000d32179986d6fa7c000000000000000000000000000000000000cdf9058c58e784200db0edeff04756c600d5c9bb5b442605f00d9c1eecf6d7436500d5743346f293b0c00d955ac7c96b0fee00d507e939ff19b4100d7c4d0c13b7781700d3300e1c2f18d9d00d5b58d90ba448c600cf7109d9daa952100cfafcdc68c83b5900c7680803f09bda0000000000000000000000000000000000000d3ea85630a88835000000000000000000000000000000000000d306d5ffda5aa5a000000000000000000000000000000000000cd798df8826cd1800d78225bc2afe0ce00d5b622467ac497f00d741f9ada2e405700d561ff62dc990ae00d5ea93c9d0a69d000d3ef72f9d2bc85400d546a4c7b2f041400d31504a10bda06000d33c99500a4659800cf2c3b82ea7b94a00cd30db56a55dd5600c5b6fb666cba634⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨173,82240,0xd58240a2473b9b900d39c19b8d8eb0a400d52cf201c4daa3d00d3338340fdf5e1c00d3a70080487f47300d182cdf2d210f8f00d3004ccd5b9d25c00cf76c23d79eaedc00cfb6624e3d9c67e00cb355cd838487f800c96f100a3f28b1e00c1be55c6541d3ef⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨360,86568,0xcdf6f97b97a71ed00cf0254bd55f8f3000cf06d366e2f5b6b00cb6f726ad36678300cba470ae3f013ca00cbc2a28d6c1343a00c3ccfc4737d162200c7234bf95ee54ab00c7830feb0c4dd1300d59671748ac30f000d14725a32d01b0a00d526796822cdd8700cfcb5613c57f42f00d37859334dd731a00cf09e357260b28900d18f3a08f685a4300cbd5cba6e1be85800cf1396249ce0d5900c7bdabe144973fa00c7358ae360899a600bdef4c7be01fb9400cdf8334a3c19b7100cf02f1a4a8323f100cf07704e352f02d00cb70b14a8326f5e00cba5af8deec1ba400cbc3e16d1bd3c1500c3d5d4c4db575a000c724d55312dd72000c7849944c045f8800d505316eb0434e400d147d45cbe013bd00d37c90415af2cdd00cfcc4f0076e9bec00d1e88d7260d5a3700cf0a803e784474b00d1054a9a9e164cf00cbd70a86917f03300cd6e570138ed70500c7bf353af88f66f00c584c4c8fa2083100bdf578da5ea23c7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨415,89570,0xcb4cafa466b4d4300cb551ccf4d085ff0000000000000000000c7f0bedaab2ca9b00c918c6f5e7fa9ae0000000000000000000c189a7615f013e200c38dc5700fb2eee00d320e1f9cd15bd400cdcac2b6960acb400d194b45e43bff9100cd370b4c9ee615b00cff3f5492e9ac0200cb5af7d0a0396b400cf044dd8ea0f96c00c92e4f99cdf17f700cb75420b2b8fc9d00c5185dd8718c33c00c37818cc1c047a100bb3a1e8f29594b20000000000000000000cb4e21c90a3cecc00cb569294ce587710000000000000000000c7f2fdb9d03790500c919f32db4490960000000000000000000c18c506bbd96c8200c38f25f7b3a93b100d1742eb59e17c5500cdccb20f981e64b00d10629bea8f444800cd385a8290aa22b00cf451d1069be51c00cb5c700ef61f5cd00cd54c327f9897b600c92f83ee0a262d400c9ed05cb576430300c519332f7942e9600c1f190e4b325e1e00bb1da8ac4b50fa9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,91002,0xc7b62089c5c9325000000000000000000000000000000000000c557294c3e7fd21000000000000000000000000000000000000bf558c7cfb4ec5000cf81d34db8ecebe00cb3063e8f5401eb00cf0a3f728d4767b00c996aeec03ac00100cd443951baa667100c7beb7436b6846f00cb4d6592328966700c57b0fc3495af8c00c7d46094c0509c200c12eafc57bf575800bfd213dcf9e010b00b752e65f81efdbf000000000000000000000000000000000000c7b87e698f76cea000000000000000000000000000000000000c5588ecea8f807d000000000000000000000000000000000000bf52418632dc0f600cdf1a2dfd5ee6c000cb323944bd9ab5300cd594f745a77f1700c9990afff00b7c900cba601629e1b6ad00c7c11c6912294d000c9b499b366b793800c57c8d126e8ec6900c73531797d81f2b00c12d3128f976cdb00bf2b0a6951b90a700b730f01f97486d6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨525,91941,0xcf1b5a8804e946d00c791fd5a287b67e00cd829cf3b71ffbf00c708f81742dac4900cbce9f5306db5f200c51c5a91dd9ff9e00c9cc9bbd8e8d40000c1c5d301c89383600c72bdfa3f6d5a4200bd208c0099dfe8700bf1f4eaf1ae789c00b33d3c191195976⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,93213,0xc13c08b420767c300c146189dd1bb1bb00c14cb46701d09a400bd951e1d8d7021100bdd54a8c8c39c3700bdf9db3f0fe850600b7155caf06ce7a100b91ffa0d37b797b00b9794c6a3223bc900c94104740ac76e100c3f5986e965201400c7aea245251484500c344325cc1017a100c5f5a7a9cc176be00c151350138730d700c3dec98f0a1a11c00bf08879ac6fa60200c1206fcb4b590eb00b9aff6d1c4eeaf500b922633ed7166bf00b1017f1f845e5fe00c13c08b420767c300c146189dd1bb1bb00c14cb46701d09a400bd951e1d8d7021100bdd54a8c8c39c3700bdf9db3f0fe850600b7155caf06ce7a100b91ffa0d37b797b00b9794c6a3223bc900c94104740ac76e100c3f5986e965201400c7aea245251484500c344325cc1017a100c5f5a7a9cc176be00c151350138730d700c3dec98f0a1a11c00bf08879ac6fa60200c1206fcb4b590eb00b9aff6d1c4eeaf500b922633ed7166bf00b1017f1f845e5fe⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,94101,0xbd7d906e452386d00bd88b60727081bc0000000000000000000bb035e3ef9892ef00bb2902fda192e090000000000000000000b3affcb9cc201de00b58f035615f8ee300c582ceecc08832400c12cfdb4e7c3a2f00c5013ebe2760dbd00bf820a85f90113200c32a7dcae8efb2900bd90794de9e223300c121adf9579d0a700bb421329ac7c5d000bd7e25f930975a700b7150a180d5f54d00b5832dc8a8ecd0500ad33ce786dd199e0000000000000000000bd7d906e452386d00bd88b60727081bc0000000000000000000bb035e3ef9892ef00bb2902fda192e090000000000000000000b3affcb9cc201de00b58f035615f8ee300c582ceecc08832400c12cfdb4e7c3a2f00c5013ebe2760dbd00bf820a85f90113200c32a7dcae8efb2900bd90794de9e223300c121adf9579d0a700bb421329ac7c5d000bd7e25f930975a700b7150a180d5f54d00b5832dc8a8ecd0500ad33ce786dd199e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨478,94098,0xb9da84bf151f6d1000000000000000000000000000000000000b75f25c4ada3849000000000000000000000000000000000000b16935dcfeae5cc00c1ce97fb75df41400bd67f622e4b710700c1343a05dd11fb100bbcf3ad9037b80000bf6806d599788e000b9e4f542d3ee27100bd621ce62a810ff00b7875e5a5efe7f900b9dbb1df0c6dc5d00b330363b3f8807600b1d104a7247a4d000a953ddf276b95e6000000000000000000000000000000000000b9da84bf151f6d1000000000000000000000000000000000000b75f25c4ada3849000000000000000000000000000000000000b16935dcfeae5cc00c1ce97fb75df41400bd67f622e4b710700c1343a05dd11fb100bbcf3ad9037b80000bf6806d599788e000b9e4f542d3ee27100bd621ce62a810ff00b7875e5a5efe7f900b9dbb1df0c6dc5d00b330363b3f8807600b1d104a7247a4d000a953ddf276b95e6⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨579,93936,0xbf165246a9aaf0d00b9b174628aa764c00bd7353838919a6400b9172155ee3566800bbb111a774fdeab00b722d48f2dcd7bd00b9a471ed125144700b3c329e03cb00f300b70cf7a8539951200af25a3891e94b7300af0095626bbd91000a548634a0d4e68e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨332,99719,0xb36fa5dbc7aeab300b37b5928953de8700b3830862ca7b96a00afbc43bd851c33800b100e141cb6819300b114adba22045947aa9170071a75f93000ab27ee64aac419400ab86cd32098e40f00bbe8f95a42e1b1d00b74e4771e433a3f00bb3267a8d7399f000b5939c007fc2d1200b94d68c31d28ae000b38844a50d7fc5b00b729f56f9437d0300b1213dff16cefdc00b3541c57b3c389600abc0dceba93a24200ab4981967e3eae000a1ddd70b0125af7⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨310,100836,0xafc0d47c4bdfce700afcdcba0a1416d80000000000000000000ad1f8c5a537bcf400ad4889355ce6c560000000000000000000a5c787d9bc5ca5900a79c840d9dd9b2900b92bb970cb741b500b394a9d4a2675e600b7743240eb1078b00b1e4bd5ef621da300b593c9f5b93a69d00afd6d3199a2176e00b36f463cd5e793100ad63d19a065b37400afc7eb99702707c00a91fabb5f9bcfec00a7bad108f3fc12a009f326f6710f7b17⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨375,101044,0xad1ad8cafce5bf1000000000000000000000000000000000000a98894a22e68573000000000000000000000000000000000000a380179696ad68500b56fcd57363083400afec740eecfee0c00b3c8a80450791bc00af275e6a835ebb000b1f1b87fba6f89000ad20f52ad675f6300afc9678ca91476e00a9b4a2de036a39500ad1f8d7e359480100a53dbd22dabc63700a50e12b2419f36b009b56d47365c7b09⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨453,101273,0xb1ca0cda6811cf500ad2f9aa38f62a6d00b11b881eb0ad6da00ab6b028e48cf05200af334923b747f1900a96002a187b577100ad158461a7c7d5900a5fd5125c1d6d4000a94b440da86bb6100a13adb39adaa1c200a131974786de83f009755e3c2bc5d205⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨310,102347,0xa587fba91f6c6bf00a594707651bffc000a59c9ec69d20a2c00a1d17e999d3ecff00a30cc1ef62328d700a32146966be84217a9b26db91beab512009d33c8af7dbe192009d953ffc133906c00af1eb8995e609d400a97657d24c16ace00ad5e4e5005a108100a7b8b8d7effc51000ab73eb683c49b2e00a5a2319e217ab9500a94506e142f974d00a32e4bbb855d1f000a56d622d647067c009dd0e6632d64ae6009d67b99aaff635d0093f7766a1aab988⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨287,103170,0xa1e15c8fba4a20400a1ef2d95f383cfa00000000000000000009f301e50a7ba6b6009f5acca8bfcc53c000000000000000000097e67322873503e0099b1810e497ff6000ab5e782e41da7a700a5c4a85d9c933c800a9a994c7fdf6dd900a50931b4fc872d200a7c3fb8efaf8cf400a1f8ccbda15e9f700a59356cae2e8109009f7733f9a912fd200a1edb5c24c0d312009b2cbf1374057fc0099e71862d0b044a009145230f3a7b43d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨350,103190,0x9f319808574a9250000000000000000000000000000000000009ba2980fb61eba5000000000000000000000000000000000000959c671ee2f6da500a7af0075035c61d00a31463e82182cc100a7062100272fec700a144eebcd93214b00a5183ba0fcdb335009f38214979e6ea400a1fa304f25afba3009bd0b551f634f97009f3a0f8ba5284aa00975078630f62e2a00972b5a95ac8a8fa008d7021abdfa9ae4⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103302,0xa50da405728fcb0009f56c4eae4e725500a3476abb58a20e1009d922246db03a6600a15c7bf9a93df14009b7f673bb6b4475009f35b48d9e3a475009911d59dd33e20d009b6d9ba65a56eaa009353a77716fcb2d009356021939db8a6008957bedf32424c7⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103969,0x97b2fd873a89d6e0097bffa9ec7122a60097c8a59e9497cf20095053e0a5acd12700952a9713c87ba4700953fb42104aa095008d42d5293f7586e008f651c83ea36070008fc72874863f24900a14e4deaf39ddc7009ba7de3f415b89b009f924d054c8470c0099ebb02e67a3dcf009da5d062ac22eed0097ce631c38feb94009b6d1ae85943b2700954cf8f0f12b61500979b1581c29b077009102abfd03fbb7a008f73d98f50472dd0085fd8f7bdced08c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104222,0x950e07e9706724300951568d18ea150d0000000000000000000915a851b1850364009187e4b8218d85e00000000000000000008b101b4c7d78ce6008bfe30784f9e601009d941f3b0ac97310097ffde48a4b02af009be63492ec2e3eb0097294cb631e39f7009b00ab51b80a19800951a780eca495180097c8dc71af2760d0091a59a8ea1fb2d00095196d68d73ff15008d586765cf8d7a5008d01604125ea3c9008351bf97f05ffa3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103652,0x914d6d6b6a5f8be0000000000000000000000000000000000008dc78861aab6f86000000000000000000000000000000000000877def2478ecab20099df33008fb36f100952fb0d71673fa1009921cff1de83c6d0093632a3716b941f009734a2c6cfe7d6e00915464922c5f801009515cfa439b8732008df93c0cd4a07410091567a41122fbed008961f3ff346cb8a0087ba0e719c07b42007b43ddec720bc8c⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103528,0x971529157e0cf6600915f124c3a6971e00954edffd428cd3d008f9996e3204d802009361b0a07ecd854008d821d305fefc820091356833b7de222008b0a9a99432479a008d58c8dbeca75e00083db2ad4c25f6f6007fc8b9b3b3aa20c0073ac2377855d41a⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104797,0x8970ecc2619377b008982c6ebe2747a900898ce28fe21585d008563f859b8841430085bece42b45c5660085eb8698b44afaf007b3472e1e60f0c2007f6ab5c482ca99e007fef2af0c659ca5009339fbff7cc5d10008d8bab65e6890a70091746d503e32f1b008bc2e28994e1771008f7aa4df5c3e4cf008993c5ba5585800008d338eb760abe09008703e38d436bdf800891f3ae2e3034ea00811ebce9bdac9ec00778c025c9e37ce100000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106750,0x857b972b6b38ca300858bfedc8e03410000000000000000000081704328dd1b2d60081cb074ac0c1c38000000000000000000075d0ac61a5b5177007b7603e780fdf3c008f5040a5beb9bc30089a472c2f67e764008d86eab2050c6b50087d4a38ffef0fdd008b842427496a9dc008596e3f3e6803030089377a3bad2b9650083018347cc89a2600853784b677c61c8007d27fb17b6184a90000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108026,0x81885b746861e170000000000000000000000000000000000007d9b68580b90c1300000000000000000000000000000000000071df281aacf0ca1008b5a0dedaaa3bc00085ae86b56a736df00898da0a4dced74c0083da1abdbfe14a80087861d0ee19b9ea008195a05d40c6923008536924842ab23d007df09c2e68fc5380081377d9db94d9eb0077bf206be5e1c9a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109032,0x875b22f580358e20081ae29d4cdba87000858a6738e84559c007fd37058ec02dd900837b75bf3eb31fb007d842cdd63534b90081214beccde7f730079a5f6c45f66c37007bfcb46c5510943006f1e690f6d16edd0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 385045738276221210294769768829278988122741200073162392929236931

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
