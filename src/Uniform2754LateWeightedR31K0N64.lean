import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N64

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,64,31⟩
def factors := Factors.ofNum 4270 5170 4433

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d344be6e6c093d900d344be6e6c093d900d344be6e6c093d900d544be6e6c093d900d544be6e6c093d900d544be6e6c093d900d744be6e6c093d900d744be6e6c093d900d744be6e6c093d900cf95ee0a070b8cf00cf44be6e6c093d900d195ee0a070b8cf00d144be6e6c093d900d395ee0a070b8cf00d344be6e6c093d900d595ee0a070b8cf00d544be6e6c093d900d795ee0a070b8cf00d744be6e6c093d900d995ee0a070b8cf00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨50,65538,0xd5d24973de6b48500d5d307d752d761e0000000000000000000d72db91ab83297400d7304d26bd295060000000000000000000d74f7f8305f945500d7634f5882bf88600d90f97eba045ee500d507ed5eb3ba7d300d96a83fd5cb4fe700d5606d1286515b700d9e35ea4b6c1ee900d5d3898d300d85100db416ab856db2b500d731effe52c724800dba399f99db0b7c00d76f6f59aed918900dbc05b07dc2830200d1f86f0a09755be0000000000000000000d721abd804ff08900d72223ffa9288160000000000000000000d77698fc68d527000d779da1a14991170000000000000000000d79f03c40b0876d00d7b80578622636200d576012e307379800d5481efe05d0aa300d5f32addd27943b00d5b60ab2dfa1b6b00d74ca581424d5bc00d72275dbff93fc000d7b9cb99510760900d77beac47151e7d00d91e7919a00059800d7c7535ddceffa400d91e8a5bf0a9a5000d3108cbf5474ae4⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨64,65538,0xd734b2ee14e6b7f000000000000000000000000000000000000d714f6535ed0eec000000000000000000000000000000000000d51277c1a232c7a00db32222964fd0a500d7196dfe84a678a00db4ce6de41bbf3800d73014ddd67bc4b00db5c26b9982c78500d735a77704ff43500db5212f7f03116000d719432c5c0677200db0b442195e6d4400d53d44415b71b3800d72eaaaa550ec4500cf67eb18342b058000000000000000000000000000000000000d77f7fe1cf95b32000000000000000000000000000000000000d757a28289954ab000000000000000000000000000000000000d551017407cf50100d7aaa20dac0a02e00d75de52ce2c1d9500d7d08ed0fd8b0ee00d779f91c76278af00d7e694fb03a5d9e00d780b48927a2ae000d7d99b246aa4f5b00d75d1001ec2f7c700d775b84345cdc6300d58706d2be80db900d392cfd4a17146a00cfafd79fe48ca3d⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨174,68897,0xd7c48ccb56190ea00d760bab9b44bd4900d7a52e71b7c2d5800d7428638546b3fa00d76dbd16dfcedd100d70972ff733374400d71c612b27d7e8200d56fb1beefe851b00d553d218963de9700d32cff1d3680eaa00d1062b44f94823100cb70b24d5a4dc29⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨343,75925,0xd500907903ba09300d50542cd6dd7bf000d50858754f776f600d306f7fb3c4779b00d320f73f350798b00d32fc7538ebcaa200cbda91bc82483bb00cf2250ac3f4ed9700cf7f7da109935e300db0caf6e94707d000d5c6a6f282ab70700d9c0f7db493d48e00d57434daba2702600d957784df6aebe500d50a7272088473a00d7cb79577482ace00d3392da4e17c73a00d5c41e8e015821800cfb883d636b605d00cf93edf44737c1500c70ec0904c6fd3400d3fdb9ccfac80bb00d5038f3ae781bbb00d506a4e2c9216c000d304b98ff4b8fbb00d31eb8d3ed791ac00d32d88e8472e2c300cbc930d88bcef6300cf1df87341b087f00cf7b25680bf50cd00d77c952419948c000d5c3f7d47127ec800d73f2e2af62923c00d571f9fcad390c800d5e9cf97be0ebc300d508bedf822e70400d5491edde6ed58100d336ef3999edf5900d34506e8c40f50f00cfb42b9d3917b4700cd0f6c199d301f600c7004bb807bb97d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨495,80929,0xd1b8786903d9e9000d1c031f10e2a2e30000000000000000000cfa25a3b5946b2800cfc8c6de88753e20000000000000000000c97f5d92688dcba00cb858f25a4ce07800d9117849362dc5c00d3c3ebed43092ef00d7abc6115940a0600d359418c842b6b300d72f73553430b2600d1c5895b3bc279000d575929a5fea1bf00cfe21cc0b0713b600d34add55b7f50e400cd12b4ff3c1889a00cb7e3dd1c6d2aab00c3506e2124b48270000000000000000000d1b1cee520ac67c00d1b97e5a96788920000000000000000000cf99b529e7a8c6100cfbff3bfeaeaa850000000000000000000c95f6179b71e25b00cb743a83edc499f00d585118b45b89d500d3be4197b21749900d5319808939850900d354b3c742cce4900d3b2d6e6173216000d1becee7ff1ab8000d30cec051dae07200cfd92c69169a0b200cfde56fcb75db1f00cd09a1d964c094300c90b30cdc98b0a300c31603ce5d97a6a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨481,84478,0xcf548d4897ee69c000000000000000000000000000000000000cd3490a9f2019c4000000000000000000000000000000000000c74c2ed48ec128600d5dae3c72581e4a00d1821583741208000d5630dc2245074700d11912d098c2ed300d3dc522a68ba4ab00cf598e5399300a200d310e567e2f420100cd4cfffbebfa62900cfafca6f22f4a4600c927c9c0716a07c00c7da2ff1cf83cc300bf5dc20742dbef3000000000000000000000000000000000000cf4b30c6a182b1c000000000000000000000000000000000000cd28c714101a8ca000000000000000000000000000000000000c724f01ada17b3600d352cf5f8c695dc00d179d9501f3502b00d1fd0546c1ca55e00d1128c10b3fe49e00d156922585d075000cf5022621832bbc00cf8ab8c6bc708a300cd40ed930256b4900cd3a268e9821eee00c911e73dfe248ef00c54d9ad1ae9f61500bf17ae19b74a81e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨431,87544,0xd106e95460863c600cf1ceaf092ec83500cf7c608beb9c20a00cd8c1dd4dbe3fb000cde67552e1101f800cbc5160f786d1d800cd04a9723b6a46d00c980f506b1a156600c96e23c2f568eec00c3d899ed6609c9b00c181be467c3e45f00b9d85253e196372⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨293,90623,0xc9051dc4d3512b500c90d21fbfe2096c00c91265d21f11e1100c54ed26fb28ff7600c58541e18c2a25c00c5a4461b7a1e0d57ebd8352b56d1aecd00bfc171b2d707a5c00c129dedfe320c5200cfee0c04fdd715600cb866eaf9c936f000cf54905d69828e800cb0393a838b084700cd98015fa75061700c915fc17bce757100cb8cf4d16f4401700c5b7f4b0b19cf4500c7d70df33a0477000c156a35b9d544f100bfa5804c56dddbe00b75f46e65b993bf00c905c322c8f6dce00c90dc759f3c648600c9130b3014b792a00c55001886ea2ef400c58670fa483d1d900c5a5753436310527ebd8a5c280d3056700bfc3c435e03f03e00c12b082167bc74500cf3d73e3c2432b300cb873f9f8b7d7cf00cdb85dd625322b000cb042077d344c5800cd09256b03ed48200c916a175b28d08b00cb049cea9fb9e4600c5b923c96dafec200c73c7da177bfb1600c157cc9d21effe300bf1846310612ae400b762b9da5b800a3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨375,92960,0xc53b97bbf8bb8b600c544b06f592f9df0000000000000000000c1a66a83edb4d0d00c1e592458ed4a670000000000000000000bb53be10725909e00bd398d7248c25f400cd38c80485611fb00c7e941330fdc62100cba49ebc66518c300c73d0bd106c3f3600c9ec2e15c96e43c00c54b0555143fd6800c7dd662b7bc36b900c307d23b71c6c5600c53496b9e467e6200bdb672499e7457800bd316d8b5be98be00b3e88c0331dd4bf0000000000000000000c54395d2914761200c54cb258e9f8bc50000000000000000000c1b487423cbccb200c1f3c750836d46d0000000000000000000bb66b592f763e5100bd48a602397481d00cf61c9bd9d1dab700c7f41e3e7b6b16500cddbc3cbf97b9d400c74425b691cea1600cd165a70425364500c55309d99c334cb00cb0dfe7047969d200c30ef4769f313d900c75d0bbca369c5400bdc5c2e29fa0f1700bf597877f1265a400b3e1e7c35fbe782⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨809,93844,0xc18564e18dfd7c9000000000000000000000000000000000000bf1bc4e5027a9de000000000000000000000000000000000000b921a80ddb34b8b00c97c4a8df76537900c528420cbc6e60000c7fb8dedd16843800c37d8127043fe7200c728075072dccd400c18dface0d7616100c5212243efd688e00bf3d2f627a22af900c17e736850aa0d300b9e3ca7d3e47d9500b978e7b42d6422800affda6a1e0c10c1000000000000000000000000000000000000c199ec42bbadfd6000000000000000000000000000000000000bf2fbd84f012169000000000000000000000000000000000000b94df23dae63c2c00cbae261434246c900c5355c418e7589500cb1f0c5ca7963f300c38f221f127c74800c94ed6c5eeebdfe00c1a2a3f07e1f37a00c7470a51f7f819300bf518ca0dc7886000c3b09769adbd58800bb0c19b9106794100bbaa5194bc9793500b14c602dd10b278⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨900,94084,0xc902d4202fca39500c17d9a8d0aedd6a00c758872633bf28200bfec6b83a24120200c5901b88d4f706400bf01eece5c0913d00c381bf650b721f400bb9670c3fcfcfaa00bfe8e8ed0d6c0a700b72122278f069f600b7c9ed3fb4228a900ad664c075ff16ab⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨532,99367,0xbb4d84fd4441cfe00bb57dc29eda39fd00bb5ea6c0939443600b7a3b21875a0e5000b7e227d4c59c38900b902df483c3c5b87eb12c87eeb2ff35500b32d227aa0c15bb00b38a70abd5b0ebf00c3b189ac91d743000bf28961d4b0165200c3111facec9c24900bd6877f364bbee100c12c3269708310a00bb63473dadb918900bf11aa9713684ff00b90e29f457cc92800bb4854a4e83b21200b3c38b383b9c7d100b35f8d00368787900ab08d9f3887b198⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨321,100287,0xb7a540c33235f9000b7b0e90f17f649c0000000000000000000b518f1f77e2b3c300b53e99fc904c4cf0000000000000000000add463d81482dc900afa642e63ed56fa00c112446433cf3ca00bb710bb0a769e6f00bf571027bbc329c00b9be0d2f11fa7d600bd7900fcb9aabd400b7b90692c77ed2c00bb5e58023fcd2bb00b557a432b19c92f00b7c441ceeaa327900b12426b0857b42500afcfdd062b1136100a74699fe554222e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨376,100390,0xb511adbade6651e000000000000000000000000000000000000b18796e22fe68e1000000000000000000000000000000000000ab8d04383bfed9b00bd5b5a258d20aaf00b7cf93be853670400bbb2bed268acc6500b718b8c2cfe1f6c00b9dfea2ea715c2a00b5174ffbfa5a5e100b7c12f2af3c0b0300b1b0ead45eb15e100b52241becc0da1c00ad46ad768392a5a00ad1e385d8354b8600a36e44576cb4554⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨456,100685,0xb9be2256c079d4600b526a9c8e7ad38300b916122f50fbd4600b3632cd76a5f27900b73083569b2c10100b15d254f373742000b516e9526f7197d00af01d9da7b478b300b1539e17121635900a9473b0ab20536800a94619f398ff37e009f6fcb71ba8bad0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨317,101914,0xad8d2874abb8c3800ad99834ed4e3c0000ada1a0942b8f27400a9de88fc4b300eb00ab13bab23db154e00ab288132b408a747ea335abd123738c200a5421c5e4a8916100a5a7684999b405e00b71ec9b4ece0d2a00b174d68ae40a6f100b56026b505f18e300afb98e66824a37a00b378bf1d5959c6100ada727cf3c09d7800b14c9b2509a563900ab35b020eb71aaa00ad7b80a17baede100a5e566d67de8f5500a57f15cd678186f009d0e4951ff69181⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨289,102922,0xa9ef154603fcd3000a9fcfb08c1e11950000000000000000000a73c6f4d8dd3c5300a767f08f53b9a380000000000000000000a101b1759e2561200a1c8fb90285528e00b3664d87e43821a00adcc63de83f6d4600b1b462166a4d46200ad0eb1fec93520200afd1b489287716900ab0353f0eba6f6300ada253f0b6639d300a784e1f2f54426200ab02b4614ee045800a33bff3b040f2df00a305f5376a3943900995fe62d145ebba⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨348,103091,0xa73e58b4efb1fbc000000000000000000000000000000000000a3b7db1319f37120000000000000000000000000000000000009db9bb1ef336db900afc08b94843077200ab1dfa2ef34dcda00af11304e60a61d800a950d962501522d00ad24eb57587945500a74501c045447cc00ab09b92c12a1cfa00a3e730292e912be00a74c4870e01d14a009f6594bee041209009f47302ecc225d20095957a6de973dd9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨413,103301,0xad1d035431625f100a7681acda430d0500ab5a40cbdbc2d2c00a5a6dd2888f1e3c00a9713f65ec8360a00a3948bcfd00980d00a7495e95ec5c7aa00a123019bbe94bc800a388019cb135b6b009b704e8b21d15d2009b7e8755b591a050091a8504b54e0c44⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨274,104335,0x9fcea10e960e03b009fdcf1c5a2df241009fe658a6ebbf3f1009d1346224d74fc1009d3c6c8f0c4e1bc009d53deee28904c57e956f40ac47305e8009773b2ef5d2bd740097e5b60090a240700a96c6977ba2abf800a3c60ac03ac4b0b00a7b542b09c9b33500a306bdfa23de25300a5c96aa7c8631e3009fecc0717a3800600a38bdd3fd6bd92f009d62bfd1ee31493009fbf2090b4a3068009915be5d78849de0097d64b4e61129ce008f44a60caa5f2b9⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨257,105068,0x9d23aae429556fc009d2bbf4b002432500000000000000000009972725ecc73ef20099a3f73f6cb681f000000000000000000093375f203b913d200950de4d8186f4ca00a5c7756a67b001500a1190e382debd4700a50fe58b591d1d2009f44213985e0b6d00a31cebb3e917235009d315f2b1a0cb4c009ff8420d42666840099c4e59c7f2da5a009d35b26b338031e0095713f2aaba2191009547c564222f545008bafe3f7ddf2d24⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨314,104979,0x997c6786f475ed60000000000000000000000000000000000009705a8e2786c9d7000000000000000000000000000000000000910f351b0fb409400a31ee80148f2659009d60043cdaef68b00a1577e915329f9c009b97c3f10ed65f7009f6abbffc8d51d2009984358d8725e0d009d452c318f3e94c009720dbd383415b1009995056a95a42010091ad69fa8afb5e00091a39a8081efe650087fcc6f4ca72f1a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104995,0x9f702e2614aefca0099c04c230261cf7009db877d5d81d263009903600bbe299ee009bcfa48f64bde270095eaecbe98dd517009999ce6aee8ee8c00936011cda673cc00095e7fd2733d9ae8008dc89f93dce8a1a008df1d9628f3da930083fa7980239eed6⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105583,0x9312b5811f0023900931b064b5f5051300932092f11eddf47008f43c49820368ea008f73c93d8ce7e7f008f8eee8700788e100872be89db60b7d700899d0ad5cd96441008b106d500109fcb009bc6b5e82cb25bb009713bec8db40f4e009b0d302ab7aa1f400953af9d140010c600991645fdb86731e0093243fbd36be3dc0095dc5997a6d367c008f9ffdd0f9a7aa800930974312ceeb35008b3a3a3bfd45e19008967e2c711e05aa007d36ac67de96e0c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106182,0x8f3c6a1fef56daa008f45c71d37028ea00000000000000000008b7af818713dd32008bb461d8c5067ff0000000000000000000830b38bf265ce760085b28a1002db7ec009905ede30ab6a6d00933c8aca43284b70097347f899c922a2009167e2fe4713bc200953df4bab9d611b008f4c33420902f770093128e00e420c10008bda001491e5fdc008f3d8174dc29a4400874b43883bbfe450081c19ce32d19ad3007599796650867a3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106463,0x8b6c401e5b9023200000000000000000000000000000000000087be71f0114afad0000000000000000000000000000000000007f0d6d9c90b2bbf00952a818b7007b3d008f6851893876e4400935e5326a07e4c2008d9804409e97d77009166c9a1b41e418008b74b3643860141008f30dfd2162d8d90087fa7bbdc33370e008b4cec767cd3c5c0081fca4ccf60a45100798b6b6f977928200000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107429,0x914df9da9873991008b919ccbbbfce28008f82e2bbc31fde90089bf58a608c3f7e008d81e4624bc4120008788aac018693b2008b34cbf0a5844b30083d5e9690e8ea3c00871b74559197202007b391fe45da9b860000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109996,0x834b1616ad794b700835d3dd04df0390008367855ee78b443007de3317e14b1d12007f41a63b0f2b5f1007f690f8ead8b659007182e8e8cc10ba00075d921efeddf633007743da59fdc1ac3008d63484527ea7fb0087a6febdfdff6f7008b8eb6377fb0b9b0085c4fec75bb97cb0089769173430141800836e8675d601db200870ac4fec2c6d6b007f81f582025e7c0008159dd448b4923200777774cc720f98e0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113426,0x7f249694f6b7f14007f341ee3293eeb300000000000000000007986976de242d84007b0d41c34daa52900000000000000000006d236fd678567680071e7e1285d772c900895a00e41ad9c6b0083968e9f0ca2b270087772422ab49f640081a2aa1b498db55008550a11df9a5b7d007f3e6a89857a9210081cb6f18ba45d3b007b3acc0aaaad32c007d41521f7d7331800738328a3d2a4d0a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116147,0x7b00b098830c1d500000000000000000000000000000000000075742108fbef30e000000000000000000000000000000000000692c85457f8e67b008539c5493ee3858007f6ce567873465a00834bdc391235cbe007d6dbd867eb2c020081213ba93296687007b0c10a458cc53f007d8223f99b95a060075f3e9d5baf20c600791dc50fc433439006f239fd7a39cb9f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118119,0x810f0a738aea792007b38dfd86c6ba0e007f19753f5e62c7f00793332a84ac52a5007bde5cb43bb52960075b24fa8ea2bd1400793363ab65e2a8100716049acbd4e7d50073b105a2a0d6a4b00656743f5b95343b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1144421878543247376799413742852160146512819206250349972198374281

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
